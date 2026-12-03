/-
  Entelia Kernel — commit, restore, reachability
  Source: `spec/kernel.md` K1.3 (selected input), K1.5 (placeholders), K1.6 (commit),
          §3 (provision), §4 (Root), §5 (lifecycle, K5.0 table), K6.4 (legal history),
          K7.2 (restore).

  The commit rule (K1.6):

      Inst(k, r̂, r)   Adm_Op(k, r)   Realize_Op(k, r, w)   LegalPath(M, w)   RecOK(k, r, w, γ)
      ─────────────────────────────────────────────────────────────────────────────────────
                (M, J, η) →_K (ApplyPath(M, w), J ‖ (η, r, w, γ), η)

  `Adm` = generic premises (`GenAdm`) + kind-specific premises (`AdmKind`). `Realize` relates the
  current state and the instantiated result to a concrete witness of the prescribed shape. No
  premise asserts validity of the target state.
-/

import Entelia.Kernel.Journal

namespace Entelia.Kernel

open Entelia.Foundation

variable {U E C Sid Auth Name : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

local notation "Rec" => Record U E Sid Auth Name C
local notation "KSt" => KState U E C Sid Auth Name
local notation "KM" => KernelModel U E C Sid Auth Name
local notation "Res" => Result E Sid Auth Name C
local notation "Env" => Envelope Sid Auth C
local notation "Step" => TStep U E C

/-! ## Helpers -/

/-- Pointwise relation between two lists. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

/-- `Out(W)`: the sum of the output values. -/
def outSum (W : IO E C) : C := W.foldr (fun x acc => x.2 + acc) 0

/-- K1.3: one Read per selected input, consuming `V(p)` from the resource `p̄`. The remainder
    `u` is taken from the current payload (checked by `LegalPath`). -/
def ReadsFor (V : IO E C) (reads : List Step) : Prop :=
  ListRel (fun (x : Ref E × C) t => ∃ u, t = TStep.read x.1.dual u x.2) V reads

/-- One Write per output value, with fixed remainders: from `base + Out(W)` the writes leave
    exactly `base` (`C` need not be cancellative, so remainders are not left to the witness). -/
def writesFrom (base : C) : IO E C → List Step
  | [] => []
  | (p, v) :: rest => TStep.write p (base + outSum rest) v :: writesFrom base rest

/-- The payload written to endpoint `p` (the incoming resource of `p̄`) is exactly `v`. -/
def Payload (M : RawState4 U E C) (p : Ref E) (v : C) : Prop :=
  ∃ hp : p.chan ∈ M.1.L, M.1.h ⟨p, hp⟩ = v

/-- Registry entry after termination of `c`: entries naming `c` are removed, others kept. -/
def dropCre : Option (CreRef × EventRef) → CreRef → Option (CreRef × EventRef)
  | some (c', reg), c => if c' = c then none else some (c', reg)
  | none, _ => none

/-! ## Placeholder instantiation (K1.5) -/

def ReqOp.mapC (f : C → C) : ReqOp Sid Name C → ReqOp Sid Name C
  | .provide s' v0 svc nm => .provide s' (f v0) svc nm
  | .app v => .app (f v)
  | op => op

def Kind.mapC (f : C → C) : Kind E Sid Auth Name C → Kind E Sid Auth Name C
  | .ord (some decl) => .ord (some { decl with op := decl.op.mapC f })
  | .prov rq g b0 => .prov rq g (f b0)
  | .rej rq reason => .rej rq (f reason)
  | κ => κ

/-- K1.5: `θ` maps each placeholder tag to the reference of this commit, so instantiation is a
    function of the source state. Fresh structural names are chosen in the witness. Selected
    inputs are not substituted: they must match channel contents as they are. -/
def inst (K : KM) (k : KSt) (r : Res) : Res :=
  let f := K.subst k.nextRef
  { r with b' := f r.b', W := r.W.map (fun x => (x.1, f x.2)), kind := r.kind.mapC f }

/-! ## Generic admissibility (K1.6) -/

/-- Kinds that may change Root's registry (K4.3). -/
def Kind.writesRegistry : Kind E Sid Auth Name C → Prop
  | .publish _ | .unpublish _ | .prov _ _ _ => True
  | _ => False

/-- Generic premises: `a` live with envelope `d`, endpoints owned, selected inputs present,
    the specification relation holds, and Root's registry changes only by its own kinds. -/
def GenAdm (K : KM) (k : KSt) (r : Res) (a : U) (d : Env) : Prop :=
  EnvAt K k.M a d ∧ d.cre = r.cre ∧
  (r.V.map Prod.fst).Nodup ∧
  (∀ x ∈ r.V, Owns k.M a x.1 ∧ Present k.M x.1 x.2) ∧
  (∀ x ∈ r.W, Owns k.M a x.1) ∧
  (K.spec d.s).step d.b r.V r.b' r.W r.kind ∧
  (K.spec d.s).B r.b' ∧
  (r.cre = .rho → ¬ r.kind.writesRegistry → ∀ n, K.registry r.b' n = K.registry d.b n)

/-- Registry `b'` equals `b` except at `n`, where it is `x`. -/
def RegUpdate (K : KM) (b b' : C) (n : Name) (x : Option (CreRef × EventRef)) : Prop :=
  K.registry b' n = x ∧ ∀ n', n' ≠ n → K.registry b' n' = K.registry b n'

/-- K5.4: Root at `ρc` (envelope `dρ`) absorbs the payloads `v₁, v₂` of the control link `e`
    of `c` into `bρ`, and its registry loses exactly the entries naming `c`. -/
def Absorbs (K : KM) (c : CreRef) (dρ : Env) (e : E) (v₁ v₂ bρ : C) : Prop :=
  (K.spec dρ.s).step dρ.b [(⟨e, .neg⟩, v₁), (⟨e, .pos⟩, v₂)] bρ [] (.absorb c) ∧
  (K.spec dρ.s).B bρ ∧
  ∀ n, K.registry bρ n = dropCre (K.registry dρ.b n) c

/-- The reader of `q` is another executor (`M5` 5.5–5.6 connect distinct executors) and
    accepts an endpoint move from `a` (K5.2). -/
def AcceptsMove (K : KM) (k : KSt) (a : U) (q : Ref E) : Prop :=
  ∃ b db, a ≠ b ∧ ReaderOf k.M q b ∧ EnvAt K k.M b db ∧ K.accepts db.s .move

/-! ## Kind-specific admissibility (§3–§5, K5.0) -/

/-- `Adm_Op` beyond `GenAdm`. -/
def AdmKind (K : KM) (k : KSt) (r : Res) (a : U) (d : Env) : Prop :=
  match r.kind with
  | .ord req =>
      Authorized K k.J r.cre .operate ∧
      ∀ decl, req = some decl → ∀ p, decl.via = some p → Owns k.M a p
  | .move cmd =>
      Authorized K k.J r.cre .move ∧
      match cmd with
      | .dup q _ => ¬ Protected K k q.chan ∧ Owns k.M a q ∧ AcceptsMove K k a q
      | .xfer p q => ¬ Protected K k p.chan ∧ Owns k.M a p ∧ Owns k.M a q ∧ AcceptsMove K k a q
  | .close e =>
      Authorized K k.J r.cre .operate ∧ ¬ Protected K k e ∧
      Owns k.M a ⟨e, .pos⟩ ∧ Owns k.M a ⟨e, .neg⟩ ∧
      -- Ready: the selection drains both directions exactly; nothing is written to `e`
      (∃ v₁ v₂, r.V = [(⟨e, .neg⟩, v₁), (⟨e, .pos⟩, v₂)] ∧
        Payload k.M ⟨e, .pos⟩ v₁ ∧ Payload k.M ⟨e, .neg⟩ v₂) ∧
      ∀ x ∈ r.W, x.1.chan ≠ e
  | .issue subj _ =>
      (K.spec d.s).roles .issuer ∧ Trusted K k.J r.cre ∧
      match subj with
      | .request rq s' =>
          ¬ HasOutcome k.J rq ∧
          ∃ info v0 svc nm, RequestInfo k.J rq info ∧ info.op = .provide s' v0 svc nm
      | .holder cre => ∃ x, Live K k.M cre x
  | .revoke g =>
      (IssuerOf k.J g r.cre ∧ Trusted K k.J r.cre) ∨ K.revokeOK k.J r.cre g
  | .prov rq g b0 =>
      (K.spec d.s).roles .provider ∧ ¬ HasOutcome k.J rq ∧
      ∃ info s' v0 svc nm α, RequestInfo k.J rq info ∧ info.target = r.cre ∧
        info.op = .provide s' v0 svc nm ∧
        Authorized K k.J info.requester (.request s') ∧
        Authorized K k.J r.cre (.provide s') ∧
        GrantOK k.J rq s' g α ∧
        (K.spec s').I b0 ∧ (K.spec s').B b0 ∧ ¬ (K.spec s').roles .root ∧
        (svc = false → r.cre = .rho ∧ Authorized K k.J info.requester (.register s')) ∧
        (∀ n, nm = some n →
          r.cre = .rho ∧ Authorized K k.J info.requester (.publish n) ∧
          K.registry d.b n = none ∧
          RegUpdate K d.b r.b' n (some (.event (k.nextRef .creation), k.nextRef .registration))) ∧
        (nm = none → r.cre = .rho → ∀ n, K.registry r.b' n = K.registry d.b n) ∧
        -- the control link can reach Root
        (∃ ρc, Live K k.M .rho ρc ∧ (a = ρc ∨ ∃ v, Owns k.M a v ∧ ReaderOf k.M v ρc)) ∧
        ∃ areq, Live K k.M info.requester areq ∧
          (areq ≠ a → ∃ u, Owns k.M a u ∧ ReaderOf k.M u areq)
  | .rej rq _ =>
      ¬ HasOutcome k.J rq ∧ ∃ info, RequestInfo k.J rq info ∧ info.target = r.cre ∧
        (info.requester ≠ r.cre →
          ∃ areq u, Live K k.M info.requester areq ∧ Owns k.M a u ∧ ReaderOf k.M u areq)
  | .publish rq =>
      r.cre = .rho ∧ (K.spec d.s).roles .root ∧ ¬ HasOutcome k.J rq ∧
      ∃ info n cre, RequestInfo k.J rq info ∧ info.target = .rho ∧ info.op = .publish n cre ∧
        Authorized K k.J info.requester (.publish n) ∧
        cre ≠ .omega ∧ cre ≠ .rho ∧ (∃ x, Live K k.M cre x) ∧
        K.registry d.b n = none ∧ RegUpdate K d.b r.b' n (some (cre, k.nextRef .registration))
  | .unpublish rq =>
      r.cre = .rho ∧ (K.spec d.s).roles .root ∧ ¬ HasOutcome k.J rq ∧
      ∃ info n, RequestInfo k.J rq info ∧ info.target = .rho ∧ info.op = .unpublish n ∧
        Authorized K k.J info.requester (.unpublish n) ∧
        K.registry d.b n ≠ none ∧ RegUpdate K d.b r.b' n none
  | .endorse rq =>
      r.cre = .rho ∧ (K.spec d.s).roles .root ∧ ¬ HasOutcome k.J rq ∧
      ∃ info cre, RequestInfo k.J rq info ∧ info.target = .rho ∧ info.op = .endorse cre ∧
        Authorized K k.J info.requester .endorse
  | .bind rq =>
      r.cre = .rho ∧ (K.spec d.s).roles .root ∧ ¬ HasOutcome k.J rq ∧
      ∃ info n reg creb areq bb db, RequestInfo k.J rq info ∧ info.target = .rho ∧
        info.op = .bind n reg ∧ K.registry d.b n = some (creb, reg) ∧
        info.requester ≠ .rho ∧ info.requester ≠ .omega ∧ creb ≠ .rho ∧ creb ≠ .omega ∧
        Live K k.M info.requester areq ∧ EnvAt K k.M bb db ∧ db.cre = creb ∧ areq ≠ bb ∧
        Authorized K k.J info.requester (.bind n reg) ∧ K.accepts db.s (.bind n reg)
  | .term =>
      r.cre ≠ .rho ∧ r.cre ≠ .omega ∧ Authorized K k.J r.cre .operate ∧
      -- no inputs or outputs of its own: the drained data are the current payloads
      r.V = [] ∧ r.W = [] ∧
      ∃ e σ ρc dρ v₁ v₂ bρ, CtlChan k r.cre e ∧ (∀ p, p ∈ k.M.1.ownedRefs a ↔ p = ⟨e, σ⟩) ∧
        EnvAt K k.M ρc dρ ∧ dρ.cre = .rho ∧ Owns k.M ρc ⟨e, σ.flip⟩ ∧
        Payload k.M ⟨e, .pos⟩ v₁ ∧ Payload k.M ⟨e, .neg⟩ v₂ ∧
        Absorbs K r.cre dρ e v₁ v₂ bρ
  | .absorb _ => False

/-! ## Realization (K1.6, K3.3, K4.5, K5.1–K5.4) -/

/-- Reads, one computation to `enc(d') + Out(W')`, writes of `W'`. -/
def Plain (K : KM) (r : Res) (a : U) (d : Env) (W' : IO E C) (w : List Step) : Prop :=
  ∃ reads, ReadsFor r.V reads ∧
    w = reads ++ [.comp a (K.enc { d with b := r.b' } + outSum W')] ++
        writesFrom (K.enc { d with b := r.b' }) W'

/-- `Realize_Op(k, r, w)`: a relation on the current state, not a function of the proposal. -/
def Realize (K : KM) (k : KSt) (r : Res) (a : U) (d : Env) (w : List Step) : Prop :=
  let d' : Env := { d with b := r.b' }
  match r.kind with
  | .ord req =>
      -- K2.4: a request sent through `via` is written there as a protocol output
      ∃ W', Plain K r a d W' w ∧
        match req with
        | some ⟨some p, op⟩ => W' = r.W ++ [(p, K.msgRequest (k.nextRef .request) op)]
        | _ => W' = r.W
  | .issue _ _ | .revoke _ | .publish _ | .unpublish _ | .endorse _ =>
      Plain K r a d r.W w
  | .rej rq reason =>
      ∃ info W', RequestInfo k.J rq info ∧ Plain K r a d W' w ∧
        ((info.requester = r.cre ∧ W' = r.W) ∨
         (∃ areq u, info.requester ≠ r.cre ∧ Live K k.M info.requester areq ∧
            Owns k.M a u ∧ ReaderOf k.M u areq ∧ W' = r.W ++ [(u, K.msgReject rq reason)]))
  | .move cmd =>
      -- writes before the move, so the source's ownership justifies them
      ∃ reads t, ReadsFor r.V reads ∧
        (match cmd with
          | .dup q σ => ∃ b f, ReaderOf k.M q b ∧ t = TStep.dup a b q f σ
          | .xfer p q => ∃ b, ReaderOf k.M q b ∧ t = TStep.xfer p q b) ∧
        w = reads ++ [.comp a (K.enc d' + outSum r.W)] ++ writesFrom (K.enc d') r.W ++ [t]
  | .close e =>
      ∃ v₁ v₂, r.V = [(⟨e, .neg⟩, v₁), (⟨e, .pos⟩, v₂)] ∧
        w = [.read ⟨e, .pos⟩ 0 v₁, .read ⟨e, .neg⟩ 0 v₂,
             .comp a (K.enc d' + outSum r.W), .redc e] ++ writesFrom (K.enc d') r.W
  | .prov rq g b0 =>
      ∃ info s' v0 svc nm α areq ρc c e σ reads W' dupS ctlS svcS,
        RequestInfo k.J rq info ∧ info.op = .provide s' v0 svc nm ∧ Issued k.J g (.request rq s') α ∧
        Live K k.M info.requester areq ∧ Live K k.M .rho ρc ∧
        ReadsFor r.V reads ∧
        -- K3.3: control link `e` (from Spawn) goes to Root unless `p = ρ`
        ((a = ρc ∧ ctlS = []) ∨
         (∃ v, a ≠ ρc ∧ Owns k.M a v ∧ ReaderOf k.M v ρc ∧ ctlS = [.xfer ⟨e, σ⟩ v ρc])) ∧
        -- service link `f` (from Duplicate) goes to the requester unless `a = p`
        ((svc = false ∧ dupS = [] ∧ svcS = []) ∨
         (∃ f σ₂, svc = true ∧ dupS = [.dup a c ⟨e, σ⟩ f σ₂] ∧
            ((areq = a ∧ svcS = []) ∨
             (∃ u, areq ≠ a ∧ Owns k.M a u ∧ ReaderOf k.M u areq ∧
                svcS = [.xfer ⟨f, σ₂⟩ u areq])))) ∧
        -- protocol output: Success to the requester (kept in `b'` for a self-request)
        ((areq = a ∧ W' = r.W) ∨
         (∃ u, areq ≠ a ∧ Owns k.M a u ∧ ReaderOf k.M u areq ∧
            W' = r.W ++ [(u, K.msgSuccess rq (.event (k.nextRef .creation))
                              (if svc then some (k.nextRef .service) else none))])) ∧
        let dc : Env := ⟨s', α, .event (k.nextRef .creation), b0⟩
        w = reads ++ [.comp a (K.enc d' + K.enc dc), .spawn a c (K.enc dc) e σ] ++
            dupS ++ ctlS ++ svcS ++ [.comp a (K.enc d' + outSum W')] ++ writesFrom (K.enc d') W'
  | .bind rq =>
      ∃ info n reg creb areq bb ea eb σa σb f σ reads W',
        RequestInfo k.J rq info ∧ info.op = .bind n reg ∧ K.registry d.b n = some (creb, reg) ∧
        Live K k.M info.requester areq ∧ Live K k.M creb bb ∧
        CtlChan k info.requester ea ∧ CtlChan k creb eb ∧
        Owns k.M a ⟨ea, σa⟩ ∧ Owns k.M a ⟨eb, σb⟩ ∧
        W' = r.W ++ [(⟨ea, σa⟩, K.msgBound rq (k.nextRef .bind) none),
                     (⟨eb, σb⟩, K.msgBound rq (k.nextRef .bind) (some info.requester))] ∧
        ReadsFor r.V reads ∧
        w = reads ++ [.comp a (K.enc d' + outSum W'),
                      .dup a bb ⟨eb, σb⟩ f σ, .xfer ⟨f, σ⟩ ⟨ea, σa⟩ areq] ++ writesFrom (K.enc d') W'
  | .term =>
      -- K5.4: hand the last endpoint to Root, Root drains and absorbs, both reductions
      ∃ ρc dρ bρ e σ v₁ v₂,
        EnvAt K k.M ρc dρ ∧ dρ.cre = .rho ∧ CtlChan k r.cre e ∧ Owns k.M a ⟨e, σ⟩ ∧
        Payload k.M ⟨e, .pos⟩ v₁ ∧ Payload k.M ⟨e, .neg⟩ v₂ ∧
        Absorbs K r.cre dρ e v₁ v₂ bρ ∧
        w = [.xfer ⟨e, σ⟩ ⟨e, σ⟩ ρc, .read ⟨e, .pos⟩ 0 v₁, .read ⟨e, .neg⟩ 0 v₂,
             .comp ρc (K.enc { dρ with b := bρ }), .redc e, .rede a]
  | .absorb _ => False

/-! ## Record (K2.1, K6.2) -/

/-- Channel names allocated by a witness, by tag. -/
def allocChans (κ : Kind E Sid Auth Name C) (w : List Step) : List (Tag × E) :=
  w.filterMap fun t => match t with
    | .spawn _ _ _ e _ => some (.control, e)
    | .dup _ _ _ f _ =>
        some (match κ with | .prov _ _ _ => .service | .bind _ => .bind | _ => .chan, f)
    | _ => none

/-- `γ` is the semantic data of this commit. -/
def RecOK (K : KM) (k : KSt) (r : Res) (d : Env) (w : List Step) (γ : Gamma E Sid Name C) : Prop :=
  γ.chans = allocChans r.kind w ∧
  (match r.kind with
    | .ord (some decl) =>
        ∃ target, γ.req = some ⟨r.cre, target, decl.op⟩ ∧
          ((decl.via = none ∧ target = r.cre) ∨
           (∃ p b, decl.via = some p ∧ ReaderOf k.M p b ∧ Live K k.M target b))
    | _ => γ.req = none) ∧
  -- exact participants, determined by the kind (K6.5)
  (match r.kind with
    | .prov rq _ _ => ∃ info, RequestInfo k.J rq info ∧
        γ.participants = [r.cre, info.requester, .event (k.nextRef .creation)]
    | .bind rq => ∃ info n reg creb, RequestInfo k.J rq info ∧ info.op = .bind n reg ∧
        K.registry d.b n = some (creb, reg) ∧ γ.participants = [r.cre, info.requester, creb]
    | .term => γ.participants = [r.cre, .rho]
    | .issue (.holder cre) _ => γ.participants = [r.cre, cre]
    | _ => γ.participants = [r.cre])

/-! ## Commit (K1.6) -/

/-- The commit of proposal `rp` from `k`. -/
inductive CommitOf (K : KM) : KSt → Res → KSt → Prop where
  | mk {k : KSt} {rp : Res} {a : U} {d : Env} {w : List Step} {γ : Gamma E Sid Name C} :
      GenAdm K k (inst K k rp) a d →
      AdmKind K k (inst K k rp) a d →
      Realize K k (inst K k rp) a d w →
      LegalPath K.ℓ k.M w →
      RecOK K k (inst K k rp) d w γ →
      CommitOf K k rp ⟨applyPath k.M w, k.J ++ [⟨k.gen, inst K k rp, w, γ⟩], k.gen⟩

/-- `k →_K^commit k'`. -/
def Commit (K : KM) (k k' : KSt) : Prop := ∃ rp, CommitOf K k rp k'

/-! ## Restore and reachability (K7.2) -/

/-- K7.2: restore the journal prefix of length `i`, advancing the generation. -/
inductive Restore (K : KM) : KSt → KSt → Prop where
  | mk {k : KSt} {i : Nat} :
      i ≤ k.J.length → K.recoveryAuthorized k.J i →
      Restore K k ⟨replay K (k.J.take i), k.J.take i, k.gen + 1⟩

/-- `→_K^all = →_K^commit ∪ →_K^restore`. -/
def KStep (K : KM) (k k' : KSt) : Prop := Commit K k k' ∨ Restore K k k'

/-- The Kernel as a state machine. -/
def kernelMachine (K : KM) : StateMachine KSt where
  δ := KStep K

/-- `Reach(k) ⟺ k₀ →_K^all* k`. -/
def Reach (K : KM) (k : KSt) : Prop :=
  (kernelMachine K).Reachable (· = K.init) k

/-! ## Legal history (K6.4) -/

/-- Every record is the commit it claims to be, from the replayed prefix, in its own generation. -/
def LegalHistory (K : KM) (J : List Rec) : Prop :=
  ∀ i rec, J[i]? = some rec →
    Commit K ⟨replay K (J.take i), J.take i, rec.gen⟩
             ⟨replay K (J.take (i + 1)), J.take (i + 1), rec.gen⟩

end Entelia.Kernel
