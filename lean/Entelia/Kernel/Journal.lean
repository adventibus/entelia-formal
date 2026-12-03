/-
  Entelia Kernel — journal semantics
  Source: `spec/kernel.md` K2.3 (resolution), K2.4 (requests and outcomes), K2.5 (authority),
          K4.2 (control links), K6.4 (replay), K6.5 (executor history).

  Every question about requests, grants, trust and protocol channels is answered from the
  journal `J`, never from data. Record `J[i]` (0-based) has index `i + 1`.
-/

import Entelia.Kernel.Basic

namespace Entelia.Kernel

open Entelia.Foundation

variable {U E C Sid Auth Name : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

local notation "Rec" => Record U E Sid Auth Name C
local notation "KSt" => KState U E C Sid Auth Name
local notation "KM" => KernelModel U E C Sid Auth Name

/-! ## State-side predicates -/

/-- K1.1: at committed states `Γ(a) = enc(d_a)` exactly. -/
def EnvAt (K : KM) (M : RawState4 U E C) (a : U) (d : Envelope Sid Auth C) : Prop :=
  M.2.lookup a = some (K.enc d)

/-- K2.3: `a = Live(k, cre)`. -/
def Live (K : KM) (M : RawState4 U E C) (cre : CreRef) (a : U) : Prop :=
  ∃ d, EnvAt K M a d ∧ d.cre = cre

/-- `a` owns live endpoint `p`. -/
def Owns (M : RawState4 U E C) (a : U) (p : Ref E) : Prop :=
  ∃ hp : p.chan ∈ M.1.L, M.1.o ⟨p, hp⟩ = a

/-- `b` owns the complement of `p` (the reader of what is written to `p`). -/
def ReaderOf (M : RawState4 U E C) (p : Ref E) (b : U) : Prop :=
  ∃ hp : p.chan ∈ M.1.L, M.1.o (Endpoint.dual (⟨p, hp⟩ : Endpoint M.1.L)) = b

/-- K1.3: the selected value `v` is present in the incoming resource of `p`. -/
def Present (M : RawState4 U E C) (p : Ref E) (v : C) : Prop :=
  ∃ hp : p.chan ∈ M.1.L, ∃ u, M.1.h (Endpoint.dual (⟨p, hp⟩ : Endpoint M.1.L)) = u + v

/-! ## Requests and outcomes (K2.3, K2.4) -/

/-- `RequestInfo(J, rq) = info`: recorded by the commit that allocated `rq`. -/
def RequestInfo (J : List Rec) (rq : EventRef) (info : ReqInfo Sid Name C) : Prop :=
  ∃ i rec, J[i]? = some rec ∧ rq = ⟨rec.gen, i + 1, .request⟩ ∧ rec.γ.req = some info

/-- A kind that is a terminal outcome of `rq`. -/
def Kind.resolves : Kind E Sid Auth Name C → EventRef → Prop
  | .prov rq _ _, x => rq = x
  | .rej rq _, x => rq = x
  | .publish rq, x => rq = x
  | .unpublish rq, x => rq = x
  | .endorse rq, x => rq = x
  | .bind rq, x => rq = x
  | _, _ => False

/-- `Outcome(J, rq)` is defined. -/
def HasOutcome (J : List Rec) (rq : EventRef) : Prop :=
  ∃ rec ∈ J, rec.r.kind.resolves rq

/-- `Registered(J, reg, n, cre)`: registration event `reg` bound `n` to `cre` — a publication of
    `n` for `cre`, or a RegisterNew provision of `n` whose child is `cre` (K4.3). -/
def Registered (J : List Rec) (reg : EventRef) (n : Name) (cre : CreRef) : Prop :=
  ∃ i rec, J[i]? = some rec ∧ reg = ⟨rec.gen, i + 1, .registration⟩ ∧
    ((∃ rq info, rec.r.kind = .publish rq ∧ RequestInfo J rq info ∧ info.op = .publish n cre) ∨
     (∃ rq g b0 info s' v0 svc, rec.r.kind = .prov rq g b0 ∧ RequestInfo J rq info ∧
        info.op = .provide s' v0 svc (some n) ∧ cre = .event ⟨rec.gen, i + 1, .creation⟩))

/-! ## Authority (K2.5) -/

/-- Issuance `g` with subject and grant value, and its issuer. -/
def Issued (J : List Rec) (g : EventRef) (subj : Subject Sid) (α : Auth) : Prop :=
  ∃ i rec, J[i]? = some rec ∧ g = ⟨rec.gen, i + 1, .issuance⟩ ∧ rec.r.kind = .issue subj α

def IssuerOf (J : List Rec) (g : EventRef) (cre : CreRef) : Prop :=
  ∃ i rec subj α, J[i]? = some rec ∧ g = ⟨rec.gen, i + 1, .issuance⟩ ∧
    rec.r.kind = .issue subj α ∧ rec.r.cre = cre

/-- Issuance `g` attributed to the child created by a Provision commit. -/
def Attributed (J : List Rec) (g : EventRef) (cre : CreRef) : Prop :=
  ∃ i rec rq b0, J[i]? = some rec ∧ rec.r.kind = .prov rq g b0 ∧
    cre = .event ⟨rec.gen, i + 1, .creation⟩

def Revoked (J : List Rec) (g : EventRef) : Prop :=
  ∃ rec ∈ J, rec.r.kind = .revoke g

/-- `Held(J, cre)`: genesis grants of the holder, issuances to an existing holder, and the
    issuance attributed at creation. -/
def Held (K : KM) (J : List Rec) (cre : CreRef) (gid : GrantId) (α : Auth) : Prop :=
  (∃ k, gid = .genesis k ∧ K.grants0[k]? = some (α, cre)) ∨
  (∃ g, gid = .issued g ∧ Issued J g (.holder cre) α) ∨
  (∃ g rq s', gid = .issued g ∧ Issued J g (.request rq s') α ∧ Attributed J g cre)

def Unrevoked (J : List Rec) : GrantId → Prop
  | .genesis _ => True
  | .issued g => ¬ Revoked J g

/-- `Authorized(k, a, x)`, with `a` given by its creation reference. -/
def Authorized (K : KM) (J : List Rec) (cre : CreRef) (x : Action Sid Name) : Prop :=
  ∃ gid α, Held K J cre gid α ∧ Unrevoked J gid ∧ K.permits α x

/-- `Trusted(J, cre)`: genesis issuers and issuers endorsed by Root. -/
def Trusted (K : KM) (J : List Rec) (cre : CreRef) : Prop :=
  cre ∈ K.trusted0 ∨
  ∃ rec ∈ J, ∃ rq info, rec.r.kind = .endorse rq ∧ RequestInfo J rq info ∧ info.op = .endorse cre

/-- `GrantOK(J, rq, s', g)`: issued for the request, not attributed, not revoked. -/
def GrantOK (J : List Rec) (rq : EventRef) (s' : Sid) (g : EventRef) (α : Auth) : Prop :=
  Issued J g (.request rq s') α ∧ (∀ cre, ¬ Attributed J g cre) ∧ ¬ Revoked J g

/-! ## Channel references and control links (K2.3, K4.2) -/

/-- Channel `e` allocated by event `r` and not removed by any later record. -/
def ChanAlloc (J : List Rec) (r : EventRef) (e : E) : Prop :=
  ∃ i rec, J[i]? = some rec ∧ r = ⟨rec.gen, i + 1, r.tag⟩ ∧ (r.tag, e) ∈ rec.γ.chans ∧
    ∀ j rec', i < j → J[j]? = some rec' → TStep.redc e ∉ rec'.w

/-- `Chan(k, r) = e`. -/
def Chan (k : KSt) (r : EventRef) (e : E) : Prop :=
  ChanAlloc k.J r e ∧ e ∈ k.M.1.L

/-- K4.2: `e` is the control link of `cre`. -/
def CtlChan (k : KSt) (cre : CreRef) (e : E) : Prop :=
  ∃ r, ctlRef cre = some r ∧ Chan k r e

/-- Channels that `move` and `close` may not touch: control links and the boundary link. -/
def Protected (K : KM) (k : KSt) (e : E) : Prop :=
  e = K.boundary ∨ ∃ cre, CtlChan k cre e

/-! ## Replay and history (K6.4, K6.5) -/

/-- K6.4: `Replay(M₀, J)` re-applies the recorded witnesses. -/
def replay (K : KM) (J : List Rec) : RawState4 U E C :=
  J.foldl (fun M rec => applyPath M rec.w) K.M0

/-- K6.5: `H(J, cre)` — indices of the records in which `cre` participated. -/
def history (J : List Rec) (cre : CreRef) : List Nat :=
  ((List.range J.length).filter fun i =>
    match J[i]? with
    | some rec => decide (cre ∈ rec.γ.participants)
    | none => false).map (· + 1)

end Entelia.Kernel
