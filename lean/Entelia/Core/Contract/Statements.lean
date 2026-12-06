/-
  Entelia-Core — Contracts: theorem statements (`spec/core.md` C8.4)

  The statements Core proves, as propositions, each for every program satisfying the named
  contract (T3) under its stated composition conditions. None changes the execution
  semantics: every hypothesis is on the run, on a conforming executor's history, or a
  composition condition. A statement whose hypothesis fails is inapplicable; the run stays
  legal.

  Proved here, because they are projections of the contracts or combinations of their
  hypotheses: R-4 (`r4`) and persistent access (`x4_persistent`). The others are open
  (C12.3 steps 2–4). Inherited and not restated: T2 (`d_T_commit`, `c_T_commit`), K7 for
  Stop (`term_refused`, `D_I`), local naming R-3 (names are distinct because `ent` is a
  partial map), refusal (an answer `refused` has no effect steps assigned, by `X1Asg`).
-/

import Entelia.Core.Contract.Registry

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]

local notation "E" => CName E0 X

/-! ## Common notions -/

/-- `cre` commits the local execution `lw` on view `Λ` at trace index `j`. -/
def CommitAt (tr : List (TrStep W X U E C)) (j : Nat) (cre : Cre U) (Λ : LView E C)
    (lw : List (LStep E C)) : Prop :=
  ∃ st w x n r, tr[j]? = some st ∧ st.l = .commit cre w x n lw ∧ st.pre.right cre = some r ∧
    r.view = Λ

/-- A history contract holds of the retained history of `cre` at every prefix of the run:
    conformance from creation on, restores included. -/
def ConformsOn (P : List (LCommit E C) → Prop) (cre : Cre U) (tr : List (TrStep W X U E C)) :
    Prop :=
  ∀ j ≤ tr.length, P (hist cre (tr.take j))

/-- An endpoint is moved by a step: transferred, or its channel closed. -/
def Moves (r : Ref E) : LStep E C → Prop
  | .xfer p _ => p = r
  | .close e => e = r.chan
  | _ => False

/-- No step of `lw` outside `S` moves an endpoint of `rs` (the no-later-move condition). -/
def NoMove (lw : List (LStep E C)) (S : List Nat) (rs : List (Ref E)) : Prop :=
  ∀ (j : Nat), ∀ t, lw[j]? = some t → j ∉ S → ∀ r ∈ rs, ¬ Moves r t

/-- The no-later-move condition of a delivery commit: nothing moves `d̄`, `g` or `r̄`, and `d`
    moves only by its transfer over `g`. -/
def DeliveryStays (lw : List (LStep E C)) (g : Ref E) (r : Option (Ref E)) (d : Ref E) : Prop :=
  ∀ t ∈ lw, ¬ Moves d.dual t ∧ ¬ Moves g t ∧ (Moves d t → t = .xfer d g) ∧
    ∀ r0, r = some r0 → ¬ Moves r0.dual t

/-- `B`'s RegistryRef does not change from `j0 + 1` to `j`. -/
def RefKept (M0 : RawState4 U E C) (ρE : EnvRep E C) (tr : List (TrStep W X U E C))
    (creB : Cre U) (j0 j : Nat) : Prop :=
  ∀ j', j0 < j' → j' ≤ j → ∀ b dB b' dB',
    (ids M0 (stateAt M0 tr j').k.J).exec b = some creB →
    (stateAt M0 tr j').k.M.2.lookup b = some dB →
    (ids M0 (stateAt M0 tr (j0 + 1)).k.J).exec b' = some creB →
    (stateAt M0 tr (j0 + 1)).k.M.2.lookup b' = some dB' → ρE.ref dB = ρE.ref dB'

/-- The run hypotheses shared by every statement: a Core run from a valid initial state with
    empty payloads. -/
def RunHyp (ℓ : C → C → Prop) (M0 : RawState4 U E C) (tr : List (TrStep W X U E C)) : Prop :=
  CRun ℓ M0 tr ∧ Valid4 M0 ∧ ∀ p, pl M0 p = 0

/-! ## X-1 (C3.4) -/

/-- C3.4, Theorem X-1. The requester `A` holds `c` and the conforming responder `R` holds
    `c̄` from the allocation of their channel (after index `j1`) until `A`'s commit at `jv`
    (H1, H-resp), with canonical names. If that commit reads `v` through `c` with
    `ans(v) = (m, ok N)`, then `R`'s retained history has a read occurrence of `m` through
    `c̄`, accepted at its view, written by `A` through `c`; a commit of `R` between that read
    and `jv` has effect steps with `ResultOf(m, c, N, S)`; and every endpoint of `N` is `A`'s
    after that commit. -/
def X1Stmt (ℓ : C → C → Prop) (M0 : RawState4 U E C) (π : Protocol E C) (Acc : Policy E C)
    (RO : Effects E C) : Prop :=
  ∀ (tr : List (TrStep W X U E C)) creA creR (c : Ref E) j1 jv Λ lw u v m Ns,
    RunHyp ℓ M0 tr → CanonAll tr → ConformsOn (X1 π Acc RO) creR tr →
    c.chan ∉ (stateAt M0 tr j1).k.M.1.L →
    HoldsOn M0 tr creA c (j1 + 1) jv → HoldsOn M0 tr creR c.dual (j1 + 1) jv →
    CommitAt tr jv creA Λ lw → LStep.read c u v ∈ lw → π.ans v = some (m, .ok Ns) →
    let hR := hist creR (tr.take (jv + 1))
    let hA := hist creA (tr.take (jv + 1))
    ∃ (o : Occ), ∃ cR cE, ∃ (S : List Nat), ∃ Λo,
      ReadOcc hR o c.dual m ∧ hR[o.1]? = some cR ∧ j1 < cR.idx ∧
      viewAt hR o = some Λo ∧ Acc Λo c.dual m ∧
      (∃ (oA : Occ), ∃ cA, WriteOcc hA oA c m ∧ hA[oA.1]? = some cA ∧ j1 < cA.idx ∧
        cA.idx ≤ cR.idx) ∧
      cE ∈ hR ∧ cR.idx ≤ cE.idx ∧ cE.idx ≤ jv ∧ RO m c.dual Ns cE.view cE.steps S ∧
      ∀ g ∈ Ns, OwnerIs M0 (stateAt M0 tr (cE.idx + 1)) creA g

/-! ## Registry (C5.2) -/

/-- C5.2, R-1 over the whole lifecycle, for a registry created at run time or in `M0`. With
    canonical names for its commits and consistency in each, if the data it has before any
    retained commit (its initial data) designates only endpoints it owns (the hypothesis on
    the creating commit), then in every state every designated endpoint (entries and `Res`)
    is the registry's. -/
def R1Stmt {N K : Type} (ℓ : C → C → Prop) (M0 : RawState4 U E C) (R : RRole N K E C) :
    Prop :=
  ∀ (tr : List (TrStep W X U E C)) creR, RunHyp ℓ M0 tr → CanonOf creR tr →
    ConformsOn (fun h => ∀ c ∈ h, R.Consist ℓ c.view c.steps) creR tr →
    (∀ j ≤ tr.length, hist (C := C) creR (tr.take j) = [] →
      ∀ b d, (ids M0 (stateAt M0 tr j).k.J).exec b = some creR →
        (stateAt M0 tr j).k.M.2.lookup b = some d →
        ∀ p, R.Desig d p → ownerOf (stateAt M0 tr j).k.M p = some b) →
    ∀ j ≤ tr.length, ∀ b d, (ids M0 (stateAt M0 tr j).k.J).exec b = some creR →
      (stateAt M0 tr j).k.M.2.lookup b = some d →
      ∀ p, R.Desig d p → ownerOf (stateAt M0 tr j).k.M p = some b

/-- C5.2, R-4 (additions only): on a history satisfying contract R, every entry a commit adds
    comes from a read occurrence of `create` or `register` of that name, in that commit or an
    earlier one, accepted by `Allow` at its read. Removals are free, so nothing is said of
    them. -/
theorem r4 {N K : Type} {π : Protocol E C} {ρE : EnvRep E C} {ℓ : C → C → Prop}
    {R : RRole N K E C} {h : List (LCommit E C)} (hc : R.Contract π ρE ℓ h) :
    ∀ k c n p, h[k]? = some c → R.Added c n p →
      ∃ (o : Occ), ∃ cb m Λ, ReadOcc h o cb m ∧ o.1 ≤ k ∧ viewAt h o = some Λ ∧ R.Allow Λ cb m ∧
        ((∃ κ, R.req m = some (.create n κ)) ∨ R.req m = some (.register n p)) := by
  obtain ⟨_, ⟨a⟩, _, _⟩ := hc
  intro k c n p hk hadd
  obtain ⟨cb, m, hr, hle, ⟨Λ, hv, hal⟩, hkind⟩ := a.ok k c n p hk hadd
  refine ⟨a.rd k n, cb, m, Λ, hr, hle, hv, hal, ?_⟩
  rcases hkind with ⟨κ, hq, _⟩ | ⟨hq, _⟩
  · exact .inl ⟨κ, hq⟩
  · exact .inr hq

/-- C5.2, R-5 and R-5′. A commit of the registry at `j`, with canonical names, executes a
    lookup with effect steps `S`: a dup across the entry `q` and the transfer of the new end
    `g` over `cb`. If nothing else in the commit moves `q̄`, `cb̄`, `g` or `ḡ`, then after the
    commit the owner of `cb̄` at the commit holds `g`, and the owner of `q̄` at the commit holds
    `ḡ`: the requester is connected to the actual counterpart of the entry by a channel
    allocated in that commit. R-5′: if the service owns `q̄` at the commit (PeerRetained),
    the requester is connected to it. -/
def R5Stmt {N K : Type} (ℓ : C → C → Prop) (M0 : RawState4 U E C) (R : RRole N K E C) :
    Prop :=
  ∀ (tr : List (TrStep W X U E C)) creR j Λ lw m cb g S n i i' q f σ creA creP,
    RunHyp ℓ M0 tr → CanonOf creR tr → CommitAt tr j creR Λ lw →
    R.req m = some (.lookup n) → R.LookupEff m cb [g] Λ lw S →
    lw[i]? = some (LStep.dup q f σ) → lw[i']? = some (LStep.xfer g cb) → i ∈ S → i' ∈ S →
    NoMove lw S [q.dual, cb.dual, g, g.dual] →
    OwnerIs M0 (stateAt M0 tr j) creA cb.dual → OwnerIs M0 (stateAt M0 tr j) creP q.dual →
    OwnerIs M0 (stateAt M0 tr (j + 1)) creA g ∧ OwnerIs M0 (stateAt M0 tr (j + 1)) creP g.dual ∧
      g.chan ∉ (stateAt M0 tr j).k.M.1.L

/-! ## Provider (C4.2) -/

/-- C4.2, V-1 and V-2. A commit of the provider at `j`, with canonical names, has effect steps
    `S` for a request: the spawn of data `v` with spawn end `q`. After the commit the child
    `b` (the owner of `q̄`) is new, has data `v`, which `Prov` allowed, and owns exactly `q̄`
    and the endpoints that steps of `S` give it: transferred over `q`, or allocated across
    `q`. The access and request endpoints are not the near ends of the child's channels
    (`childFar`), otherwise a dup across one of them would give the child one more end. -/
def V12Stmt (ℓ : C → C → Prop) (M0 : RawState4 U E C) (env : EnvClause E C) (P : PRole E C) :
    Prop :=
  ∀ (tr : List (TrStep W X U E C)) creP j Λ lw m ρ Ns S i q v acc hand,
    RunHyp ℓ M0 tr → CanonOf creP tr → CommitAt tr j creP Λ lw →
    ProvEffWith env P m ρ Ns Λ lw S i q v acc hand →
    (∀ a ∈ acc, a.k ∉ childFar q acc hand) → (∀ cb, ρ = some cb → cb ∉ childFar q acc hand) →
    ∃ b, ownerOf (stateAt M0 tr (j + 1)).k.M q.dual = some b ∧
      b ∉ (stateAt M0 tr j).k.M.2.dom ∧ (stateAt M0 tr (j + 1)).k.M.2.lookup b = some v ∧
      ∀ r, ownerOf (stateAt M0 tr (j + 1)).k.M r = some b ↔
        r = q.dual ∨ (∃ a ∈ acc, r = a.child) ∨ (∃ hd, hand = some hd ∧ r = hd.h)

/-- C4.2, V-2′. Under the no-later-move condition on `q`, `g` and the far access ends, the
    counterparts of the child's endpoints at the end of the creating commit are: of `q̄`, the
    provider; of `h`, the owner of `ρ̄` at the commit; of the access end for `k`, the owner of
    `k̄` at the commit. The condition also keeps `k̄` and `ρ̄` in place within the commit (they
    move only if the provider holds them). -/
def V2'Stmt (ℓ : C → C → Prop) (M0 : RawState4 U E C) (env : EnvClause E C) (P : PRole E C) :
    Prop :=
  ∀ (tr : List (TrStep W X U E C)) creP j Λ lw m ρ Ns S i q v acc hand,
    RunHyp ℓ M0 tr → CanonOf creP tr → CommitAt tr j creP Λ lw →
    ProvEffWith env P m ρ Ns Λ lw S i q v acc hand →
    NoMove lw S (childFar q acc hand ++ acc.map (fun a => a.k.dual) ++
      (match ρ with | some cb => [cb.dual] | none => [])) →
    let s := stateAt M0 tr j
    let s' := stateAt M0 tr (j + 1)
    OwnerIs M0 s' creP q ∧
    (∀ a ∈ acc, ∀ cre, OwnerIs M0 s cre a.k.dual → OwnerIs M0 s' cre a.child.dual) ∧
    (∀ hd cb, hand = some hd → ρ = some cb → ∀ cre, OwnerIs M0 s cre cb.dual →
      OwnerIs M0 s' cre hd.g)

/-! ## Environments (C6.1, C6.2) -/

/-- C6.2 X4.1, historical delivery correctness. A delivery commit of `A` at `j` with canonical
    names gives the child `d` over `g`. For inheritance or substitution through `r`, if `R`
    owns `r̄` at the commit; for Self or framing (`r = none`), with `R = A`. If nothing else in
    the commit moves `d`, `d̄` or `g`, then right after it `R` owns `d̄` and the owner of `ḡ`
    at the commit owns `d`. -/
def X41Stmt (ℓ : C → C → Prop) (M0 : RawState4 U E C) (π : Protocol E C) : Prop :=
  ∀ (tr : List (TrStep W X U E C)) creA creR creB j Λ lw g r d,
    RunHyp ℓ M0 tr → CanonOf creA tr → CommitAt tr j creA Λ lw → Delivery π g r d lw →
    DeliveryStays lw g r d →
    (match r with
     | some r0 => OwnerIs M0 (stateAt M0 tr j) creR r0.dual
     | none => creR = creA) →
    OwnerIs M0 (stateAt M0 tr j) creB g.dual →
    OwnerIs M0 (stateAt M0 tr (j + 1)) creR d.dual ∧ OwnerIs M0 (stateAt M0 tr (j + 1)) creB d

/-- C6.2 X4.2, persistent access at `j`: from the delivery (after `jd`) `R` keeps `d̄` and `B`
    holds `d`, and from `B`'s acceptance (after `ja`) its RegistryRef is `Endpoint(d)`. These
    are hypotheses, not contracts. -/
theorem x4_persistent {M0 : RawState4 U E C} {ρE : EnvRep E C}
    {tr : List (TrStep W X U E C)} {creB creR : Cre U} {d : Ref E} {jd ja j : Nat}
    (hR : HoldsOn M0 tr creR d.dual (jd + 1) j) (hB : HoldsOn M0 tr creB d (jd + 1) j)
    (href : ∀ j', ja < j' → j' ≤ j → ∀ b dB,
      (ids M0 (stateAt M0 tr j').k.J).exec b = some creB →
      (stateAt M0 tr j').k.M.2.lookup b = some dB → ρE.ref dB = some (.endpoint d))
    (hd : jd < j) (ha : ja < j) (hdata : ∀ b, (ids M0 (stateAt M0 tr j).k.J).exec b = some creB →
      ∃ dB, (stateAt M0 tr j).k.M.2.lookup b = some dB) :
    PersistentAccess M0 ρE (stateAt M0 tr j) creB creR d := by
  obtain ⟨b, hb, ho⟩ := hB j (by omega) (Nat.le_refl _)
  obtain ⟨dB, hdB⟩ := hdata b hb
  exact ⟨b, dB, hb, hdB, href j ha (Nat.le_refl _) b dB hb hdB, ho,
    hR j (by omega) (Nat.le_refl _)⟩

/-- C6.2 X4.3, observed return. If a view of `B` under a held right contains `d̄`, then `B`
    owns `d̄` in the actual state (with canonical names), so its persistent access to any
    other registry through `d` fails. The converse does not hold. -/
def X43Stmt (ℓ : C → C → Prop) (M0 : RawState4 U E C) : Prop :=
  ∀ (tr : List (TrStep W X U E C)) creB j r (p : Ref E),
    RunHyp ℓ M0 tr → CanonOf creB tr → (stateAt M0 tr j).right creB = some r →
    r.view.owned p → OwnerIs M0 (stateAt M0 tr j) creB p

/-! ## The composition unit (C6.4) -/

/-- C6.4 as one theorem. `A` (holding `cb̄`) requests `B` from `P`: at `j2` `P` provisions with
    `Pending(h)` and hands `g` to `A`; at `j4` `A` delivers `d` into `R` (inheritance through
    `r`, or framing with `R = A`); at `j5` `B`, still pending, becomes ready. Under the
    composition conditions (H1: `A` keeps `g`; H2: no other `env` message on `g` until
    acceptance; H3: `B` conforms to the child's clause and keeps `h`; retention of `d` and `d̄`;
    `B` keeps its reference), at `j`: `B` exists with the data `v` that `Prov` allowed, `A`
    holds `g` with `ḡ = h` held by `B`, and `B` has persistent access to `R` through the
    endpoint `A` delivered. -/
def CompositionStmt (ℓ : C → C → Prop) (M0 : RawState4 U E C) (π : Protocol E C)
    (ρE : EnvRep E C) (P : PRole E C) : Prop :=
  ∀ (tr : List (TrStep W X U E C)) creA creP creB creR j2 j4 j5 j ΛP lwP m cb S i q v acc hd
    ΛA lwA r d ΛB lwB,
    RunHyp ℓ M0 tr → CanonAll tr → j2 < j4 → j4 < j5 → j5 < j →
    -- provisioning (V-1, V-2) with E3
    CommitAt tr j2 creP ΛP lwP →
    ProvEffWith (EnvProv ρE) P m (some cb) [hd.g] ΛP lwP S i q v acc (some hd) →
    ρE.ref v = some (.pending hd.h) →
    NoMove lwP S (childFar q acc (some hd) ++ [cb.dual]) →
    OwnerIs M0 (stateAt M0 tr j2) creA cb.dual →
    OwnerIs M0 (stateAt M0 tr (j2 + 1)) creB q.dual →
    -- delivery (C6.1 E3) with H1 and H2
    HoldsOn M0 tr creA hd.g (j2 + 1) j →
    CommitAt tr j4 creA ΛA lwA → Delivery π hd.g r d lwA → DeliveryStays lwA hd.g r d →
    (match r with
     | some r0 => OwnerIs M0 (stateAt M0 tr j4) creR r0.dual
     | none => creR = creA) →
    (∀ c ∈ hist creA tr, c.idx ≠ j4 → j2 < c.idx → c.idx ≤ j5 → envWrites π hd.g c.steps = 0) →
    -- acceptance (H3)
    HoldsOn M0 tr creB hd.h (j2 + 1) j → ConformsOn (ChildOK π ρE) creB tr →
    CommitAt tr j5 creB ΛB lwB → ρE.ref ΛB.priv = some (.pending hd.h) →
    (∀ ΛB', lviewAfter ΛB lwB = some ΛB' → ∃ d', ρE.ref ΛB'.priv = some (.endpoint d')) →
    -- retention
    HoldsOn M0 tr creR d.dual (j4 + 1) j → HoldsOn M0 tr creB d (j4 + 1) j →
    RefKept M0 ρE tr creB j5 j →
    (∃ b, (ids M0 (stateAt M0 tr (j2 + 1)).k.J).exec b = some creB ∧
      (stateAt M0 tr (j2 + 1)).k.M.2.lookup b = some v) ∧
    OwnerIs M0 (stateAt M0 tr j) creA hd.g ∧ OwnerIs M0 (stateAt M0 tr j) creB hd.h ∧
    PersistentAccess M0 ρE (stateAt M0 tr j) creB creR d

end Entelia.Core
