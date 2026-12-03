/-
  Entelia Engine — Indexer contracts and proof obligations
  Source: `spec/engine.md` §8 (E8.2).

  Notation: `R = runtime C W U` is the Runtime with Engine configuration `C`, Workers `W` and
  Users `U`; `K = KP.model` is the Engine's Kernel instance.

  **Indexer contracts.** The Engine builds every transaction and its condition itself. What it
  delegates to its Indexer are read plans over the Store and their answers. The contracts say
  what an answer must mean, for every valid Store that agrees with what was read:
  - `ValSound`: a commit plan whose transaction applies yields a valid Store that decodes to a
    Kernel commit of the decoded state; in the trusted mode only for results the mode admits
    (`adm`, E4.6), in the checked modes for all (`adm = ⊤`);
  - `ValWindow`: a plan for an attempt commits the stored attempt's job and selects only
    window rows on endpoints of its context;
  - `ValFaithful`: the plan commits exactly the validated proposal; `BoundarySafe`: proposals
    for a connection act as `ω` on its endpoint only, and endpoints are not shared by Users;
  - `ValStamp`: the job's stamp is the executor's canonical stamp at the plan's base, so a job
    commits at most once along a chain;
  - `CtxSound`: a draft's context is committed data of its version;
  - `RestoreSound`: a restore target whose transaction applies yields a Kernel restore;
  - `CacheFrame`: the cache invariant survives each auxiliary transaction kind of the Engine;
    `GenesisValid`: the genesis Store is valid;
  - `OutSound` (`BoundaryContracts`): the outbox plan answers only the connection's outbox
    entries. Input deduplication by sequence number is the boundary specification's (`ω`)
    business and the User's; no Engine theorem rests on it;
  - `ConfBounded`: read plans take a bounded number of bounded reads; plans and drafts are
    bounded;
  - `ValComplete`, `CtxComplete`: what realizability and recovery need.
  Reads are taken at different times; a read agrees with a later Store on the immutable keys
  (versions, nodes, objects, attempt records) still present (`AgreeImm`). Everything else a
  plan depends on is in its transaction's condition.

  **Obligations** E-T1 … E-T12, User isolation and the main implication
  `WorkerContracts W → SafeRuntime` are stated as propositions, each under the contracts it
  needs. Proved here:
  - E-T1 (model contracts): `enc` is injective for every parameter choice (`e_T1`);
  - E-T2 (state ownership): only the Engine changes the Store (`e_T2`);
  - E-T8 (faults): every fault leaves the Store unchanged (`e_T8`);
  - E-T9 (Engine replacement): a crashed Engine restarts at a new incarnation with the Store
    intact (`e_T9`);
  - in the checked modes every result is admitted (`admitted_checked`);
  - the genesis Store decodes to `k₀` (`decode_genesis`, `Representation.lean`).
-/

import Entelia.Engine.Worker
import Entelia.Kernel.Obligations

set_option linter.unusedSectionVars false

namespace Entelia.Engine

open Entelia.Foundation Entelia.Kernel

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

local notation "St" => Store Sid Auth WId UId
local notation "KM" => KernelModel Id Id (Bag Sid Auth) Sid Auth Nat
local notation "KSt" => KState Id Id (Bag Sid Auth) Sid Auth Nat
local notation "Cf" => Conf Sid Auth WId UId
local notation "RM" => RMachine Sid Auth WId UId
local notation "TX" => Txn Key (Val Sid Auth WId UId)

/-! ## Reads and agreement -/

/-- Keys whose present values never change: versions, tree nodes, objects, attempt records. -/
def Key.imm : Key → Bool
  | .ver _ | .node _ | .obj _ | .att _ => true
  | _ => false

/-- Every read agrees with `s` on the immutable keys still present in `s`. -/
def AgreeImm (s : St) (rs : List St) : Prop :=
  ∀ ρ ∈ rs, ∀ k, k.imm = true → ρ k ≠ none → s k ≠ none → s k = ρ k

/-- The reads a plan makes on a quiet Store `s`, with fuel `n`: each read is `s` restricted to
    the keys the plan asks next. -/
def runQ {A : Type} (q : Query Sid Auth WId UId A) (s : St) : Nat → List St → List St
  | 0, rs => rs
  | n + 1, rs =>
    match q.next rs with
    | some ks => runQ q s n (rs ++ [restrict s ks])
    | none => rs

/-- A read plan has finished on reads `rs` with answer `a`. -/
def Answered {A : Type} (q : Query Sid Auth WId UId A) (rs : List St) (a : A) : Prop :=
  q.next rs = none ∧ q.answer rs = a

/-- The Kernel state of version `v` at generation `η` (E2.4, for a version other than the
    head). -/
def decodeAt (K : KM) (s : St) (v : Id) (η : Nat) : Option KSt :=
  match verOf (s (.ver v)) with
  | none => none
  | some r => (chain s (r.depth + 1) v).map fun l =>
      let J := (chainRecs l).map (Record.mapH (resolve s))
      ⟨replay K J, J, η⟩

/-! ## Stamps (E2.5) -/

/-- Versions `v` and `w` give executor `cre` the same envelopes. -/
def EnvSameAt (K : KM) (s : St) (v w : Id) (cre : CreRef) : Prop :=
  ∀ k k' : KSt, decodeAt K s v 0 = some k → decodeAt K s w 0 = some k' →
    ∀ a d, d.cre = cre → (EnvAt K k.M a d ↔ EnvAt K k'.M a d)

/-- Position `i` of chain `l` changes executor `cre`: the genesis version, a record `cre`
    initiated, or a change of `cre`'s envelope. -/
def ChangesAt (K : KM) (s : St) (l : List (Id × VerRec Sid Auth)) (cre : CreRef) (i : Nat) : Prop :=
  ∃ h : i < l.length,
    i = 0 ∨ (∃ rec, (l[i]'h).2.record = some rec ∧ rec.r.cre = cre) ∨
    ∃ hi : 0 < i, ¬ EnvSameAt K s (l[i - 1]'(by omega)).1 (l[i]'h).1 cre

/-- `ν` is the stamp of `cre` at version `v`: the last version on `v`'s chain that changes
    `cre`. It is unique, so a job `(cre, ν)` names one interval of the chain. -/
def StampOK (K : KM) (s : St) (v : Id) (cre : CreRef) (ν : Id) : Prop :=
  ∃ r l, verOf (s (.ver v)) = some r ∧ chain s (r.depth + 1) v = some l ∧
    ∃ i, ∃ h : i < l.length, (l[i]'h).1 = ν ∧ ChangesAt K s l cre i ∧
      ∀ j, i < j → ¬ ChangesAt K s l cre j

/-- The context of attempt `A` covers proposal `r`: every endpoint is one of the attempt's,
    and every selected input row is a window row on its endpoint, within its multiplicity. -/
def Covers (A : AttRec Sid Auth WId) (r : PRes Sid Auth) : Prop :=
  (∀ pv ∈ r.V ++ r.W, ∃ χ, (pv.1, χ) ∈ A.ctx.eps) ∧
  ∀ pv ∈ r.V, ∃ rs', pv.2 = .rows rs' ∧
    ∀ am ∈ rs', ∃ row ∈ A.ctx.win, row.p = pv.1 ∧ row.atom = am.1 ∧ am.2 ≤ row.mult

/-! ## Bounded proposals (E5.1) -/

/-- Rows of an inline physical value; trees are not allowed in a proposal. -/
def PVal.inlineRows : PVal Sid Auth → Option Nat
  | .rows rs => some rs.length
  | .tree _ _ => none

/-- `Bounded_B(r̂)`: at most `B` selected inputs and outputs in all, every value inline, at
    most `B` rows in all. -/
def BoundedP (B : Nat) (r : PRes Sid Auth) : Prop :=
  r.V.length + r.W.length ≤ B ∧
  ∃ n, ((r.V ++ r.W).map fun pv => pv.2.inlineRows).foldr
        (fun a acc => match a, acc with | some x, some y => some (x + y) | _, _ => none)
        (r.b'.inlineRows) = some n ∧ n ≤ B

/-- The physical proposal `r̂` represents the logical proposal `rp` in Store `s`. -/
def Represents (s : St) (r : PRes Sid Auth) (rp : Result Id Sid Auth Nat (Bag Sid Auth)) : Prop :=
  r.mapH (resolve s) = rp

/-! ## Indexer contracts

The contracts are stated against read provenance: a plan's reads are restrictions of Store
states of a history `S`, valid states that agree on immutable keys (in a run: its states,
`Prov.VJ.trace`, `Agree.imm_agree`). Agreement alone is not provenance: a read agreeing with a
Store on immutable keys need not come from it. Historical facts (what a context or an outbox
describes) hold at a state the reads came from; conditions that must hold when a transaction
applies are stated at the application state, which is also in the history. -/

section Contracts

/-- A history: valid Store states that agree on immutable keys. -/
def Hist (K : KM) (cacheOK : St → Prop) (S : St → Prop) : Prop :=
  (∀ s, S s → SValid K cacheOK s) ∧
  ∀ s s' k w w', S s → S s' → k.imm = true → s k = some w → s' k = some w' → w = w'

/-- Read provenance: every read is the restriction of a state of history `S`. -/
def ReadFrom (S : St → Prop) (rs : List St) : Prop :=
  ∀ ρ ∈ rs, ∃ s, S s ∧ ∀ k, ρ k ≠ none → ρ k = s k

theorem Hist.agreeImm {K : KM} {cacheOK : St → Prop} {S : St → Prop} (hS : Hist K cacheOK S)
    {s : St} (hs : S s) {rs : List St} (hr : ReadFrom S rs) : AgreeImm s rs := by
  intro ρ hρ k hk h1 h2
  obtain ⟨s₁, hs₁, hag⟩ := hr ρ hρ
  rw [hag k h1]
  cases hw : s k with
  | none => exact absurd hw h2
  | some w =>
    cases hw' : s₁ k with
    | none => rw [hag k h1, hw'] at h1; exact absurd rfl h1
    | some w' => rw [hS.2 s s₁ k w w' hs hs₁ hk hw hw']

/-- Results the mode admits for an origin in Store `s`: User results always (they are always
    checked); Worker results when the stored attempt's context admits them. -/
def AdmitIn (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop) (s : St) :
    Origin WId UId → PRes Sid Auth → Ev → Prop
  | .worker x _, r, ev => ∀ A, attOf (s (.att x)) = some A → adm A.ctx r ev
  | .user .., _, _ => True

/-- Commit plans are sound (E4.3, E4.4). -/
def ValSound (K : KM) (C : Cf) (cacheOK : St → Prop)
    (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop) : Prop :=
  ∀ (S : St → Prop) (s : St) o r ev v' rs P, Hist K cacheOK S → S s → ReadFrom S rs →
    AdmitIn adm s o r ev →
    Answered (C.valQ o r ev v') rs (some P) → (txCommit o v' P).applies s = true →
    SValid K cacheOK ((txCommit o v' P).apply s) ∧
    ∃ (k k' : KSt), ∃ rp, decode K s = some k ∧ decode K ((txCommit o v' P).apply s) = some k' ∧
      CommitOf K k rp k'

/-- A plan for an attempt commits the stored attempt's job, with its executor, and selects only
    window rows on endpoints of the attempt's context (E4.3 checks 3–4). -/
def ValWindow (K : KM) (C : Cf) (cacheOK : St → Prop) : Prop :=
  ∀ (S : St → Prop) (s : St) x k r ev v' rs P, Hist K cacheOK S → S s → ReadFrom S rs →
    Answered (C.valQ (.worker x k) r ev v') rs (some P) →
    (txCommit (.worker x k) v' P).applies s = true →
    ∃ A, attOf (s (.att x)) = some A ∧ P.job = some A.job ∧ P.record.r.cre = A.job.1 ∧
      Covers A P.record.r

/-- The job's stamp is current at the plan's base (E4.3 check 2). -/
def ValStamp (K : KM) (C : Cf) (cacheOK : St → Prop) : Prop :=
  ∀ (S : St → Prop) (s : St) x k r ev v' rs P, Hist K cacheOK S → S s → ReadFrom S rs →
    Answered (C.valQ (.worker x k) r ev v') rs (some P) →
    (txCommit (.worker x k) v' P).applies s = true →
    ∃ A, attOf (s (.att x)) = some A ∧ StampOK K s P.base A.job.1 A.job.2

/-- The plan commits exactly the proposal validated: the Worker's result, or the Engine's own
    proposal for `ω` (E4.3, E6.2). -/
def ValFaithful (K : KM) (C : Cf) (cacheOK : St → Prop) : Prop :=
  ∀ (S : St → Prop) (s : St) o r ev v' rs P, Hist K cacheOK S → S s → ReadFrom S rs →
    Answered (C.valQ o r ev v') rs (some P) → (txCommit o v' P).applies s = true →
    P.record.r = r

/-- The boundary policy (E6.1, E6.2): proposals for a connection are commits of `ω` on its
    endpoint only, and distinct Users never get the same endpoint. -/
def BoundarySafe (C : Cf) : Prop :=
  (∀ (A : AssocRec UId) seq o, (C.omegaIn A seq o).cre = .omega ∧
    ∀ pv ∈ (C.omegaIn A seq o).V ++ (C.omegaIn A seq o).W, pv.1 = A.p) ∧
  (∀ (A : AssocRec UId) seq, (C.omegaAck A seq).cre = .omega ∧
    ∀ pv ∈ (C.omegaAck A seq).V ++ (C.omegaAck A seq).W, pv.1 = A.p) ∧
  ∀ l l' cred cred' p p' χ χ' op op', C.admit l cred = some (p, χ, op) →
    C.admit l' cred' = some (p', χ', op') → p = p' → l = l'

/-- A draft's context is committed data of the version it was read from (E4.1, E-T3): at a
    state `s₀` the reads came from, the executor's envelope, owned endpoints with their
    allocations, window rows present on their endpoints, and the job's stamp. The objects it
    names are among the draft's objects in every state of the history. Whether the objects are
    still available is not a historical fact: the creation transaction checks their counts. -/
def CtxSound (K : KM) (C : Cf) (cacheOK : St → Prop) : Prop :=
  ∀ (S : St → Prop) a rs D, Hist K cacheOK S → ReadFrom S rs → Answered (C.ctxQ a) rs (some D) →
    D.job.1 = a ∧ (∃ s₀, S s₀ ∧ StampOK K s₀ D.ctx.ver a D.job.2 ∧
    ∃ k : KSt, decodeAt K s₀ D.ctx.ver 0 = some k ∧ ∃ u d, EnvAt K k.M u d ∧ d.cre = a ∧
      D.ctx.s = d.s ∧ D.ctx.α = d.α ∧ D.ctx.cre = d.cre ∧ resolve s₀ D.ctx.b = d.b ∧
      (∀ pc ∈ D.ctx.eps, Owns k.M u pc.1 ∧ ChanAlloc k.J pc.2 pc.1.chan) ∧
      (∀ pc ∈ D.ctx.eps, Present k.M pc.1
        (rowsBag s₀ ((D.ctx.win.filter fun row => decide (row.p = pc.1)).map fun row =>
          (row.atom, row.mult))))) ∧
    ∀ s, S s → ∀ o ∈ ctxObjs s D.ctx, o ∈ D.objs

/-- Restore targets are sound (E7.3): the transaction yields a Kernel restore, which requires
    `RecoveryAuthorized`. -/
def RestoreSound (K : KM) (C : Cf) (cacheOK : St → Prop) : Prop :=
  ∀ (S : St → Prop) (s : St) i rs v η t κ (l : UId), Hist K cacheOK S → S s → ReadFrom S rs →
    Answered (C.restoreQ i) rs (some (v, η, t)) → (txRestore v η t i κ l).applies s = true →
    SValid K cacheOK ((txRestore v η t i κ l).apply s) ∧
    ∃ k k' : KSt, decode K s = some k ∧ decode K ((txRestore v η t i κ l).apply s) = some k' ∧
      Restore K k k'

/-- The Engine's auxiliary transactions: every kind other than commit and restore. -/
inductive Aux : TX → Prop where
  | read (ks) : Aux (readTx ks)
  | create (x A rcs) : Aux (txCreate x A rcs)
  | stage (x k o b) : Aux (txStage x k o b)
  | stageU (κ l o b) : Aux (txStageU κ l o b)
  | fail (x k) : Aux (txFail x k)
  | assoc (κ A) : Aux (txAssoc κ A)
  | close (κ l) : Aux (txClose κ l)
  | colObj (o m) : Aux (txColObj o m)
  | colVer (v hv η r p rcs) : Aux (txColVer v hv η r p rcs)
  | colAtt (x st rcs) : Aux (txColAtt x st rcs)

/-- The cache invariant survives each auxiliary transaction that applies to a valid Store. -/
def CacheFrame (K : KM) (cacheOK : St → Prop) : Prop :=
  ∀ (s : St) (T : TX), Aux T → SValid K cacheOK s → T.applies s = true → cacheOK (T.apply s)

/-- The genesis Store is valid. -/
def GenesisValid (K : KM) (C : Cf) (cacheOK : St → Prop) : Prop :=
  SValid K cacheOK (genesisStore C.idx0 C.cache0)

/-- A read plan takes at most `Q` reads of at most `L` keys. -/
def QueryBounded {A : Type} (q : Query Sid Auth WId UId A) (Q L : Nat) : Prop :=
  ∀ rs : List St, (Q ≤ rs.length → q.next rs = none) ∧ ∀ ks, q.next rs = some ks → ks.length ≤ L

/-- A node of at most `L` rows, children or bytes. -/
def Node.bounded (L : Nat) : Node Sid Auth → Prop
  | .inner cs => cs.length ≤ L
  | .leaf rs => rs.length ≤ L
  | .ix b => b.length ≤ L

/-- E5.2: bounded reads, plans, drafts and outboxes, in keys and in value size: records of
    bounded proposals and witnesses, contexts of bounded endpoints and windows, bounded
    nodes. -/
def ConfBounded (C : Cf) (Q L : Nat) : Prop :=
  (∀ a, QueryBounded (C.ctxQ a) Q L) ∧ (∀ o r ev v', QueryBounded (C.valQ o r ev v') Q L) ∧
  (∀ i, QueryBounded (C.restoreQ i) Q L) ∧ (∀ A, QueryBounded (C.outQ A) Q L) ∧
  (∀ o r ev v' rs P, (C.valQ o r ev v').answer rs = some P →
    P.staged.length + P.rcs.length + P.idxW.length ≤ L ∧ BoundedP L P.record.r ∧
    P.record.w.length ≤ L ∧ ∀ e ∈ P.idxW, e.2.bounded L) ∧
  (∀ a rs D, (C.ctxQ a).answer rs = some D →
    D.objs.length ≤ L ∧ D.ctx.eps.length ≤ L ∧ D.ctx.win.length ≤ L) ∧
  (∀ A rs, ((C.outQ A).answer rs).length ≤ L)

/-- The outbox plan answers only entries of the connection's endpoint's outbox in the decoded
    state of a Store state the reads came from (E6.2), for the boundary's outbox view
    `outbox k p`. -/
def OutSound (K : KM) (C : Cf) (cacheOK : St → Prop)
    (outbox : KSt → Ref Id → List (Nat × Blob)) : Prop :=
  ∀ (S : St → Prop) (A : AssocRec UId) rs, Hist K cacheOK S → ReadFrom S rs →
    (C.outQ A).next rs = none →
    ∀ e ∈ (C.outQ A).answer rs, ∃ s₀, S s₀ ∧ ∃ k, decode K s₀ = some k ∧ e ∈ outbox k A.p

/-- The boundary contracts (E6.2). -/
structure BoundaryContracts (K : KM) (C : Cf) (cacheOK : St → Prop)
    (outbox : KSt → Ref Id → List (Nat × Blob)) : Prop where
  out : OutSound K C cacheOK outbox

/-- The Indexer contracts needed for safety, in a mode admitting `adm`. -/
structure Contracts (K : KM) (C : Cf) (cacheOK : St → Prop)
    (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop) : Prop where
  val : ValSound K C cacheOK adm
  faithful : ValFaithful K C cacheOK
  window : ValWindow K C cacheOK
  stamp : ValStamp K C cacheOK
  boundary : BoundarySafe C
  ctx : CtxSound K C cacheOK
  restore : RestoreSound K C cacheOK
  frame : CacheFrame K cacheOK
  genesis : GenesisValid K C cacheOK

end Contracts

/-! ## Completeness contracts -/

/-- Completeness of validation (realizability): for an admissible Kernel commit with a bounded
    proposal, from an active attempt of its executor whose context covers it, whose stamp is
    current at the head, and with acceptable evidence, honest reads for any fresh version `v'`
    lead to a plan whose transaction applies and decodes to a commit of the same proposal. -/
def ValComplete (K : KM) (C : Cf) (cacheOK : St → Prop) (B Q : Nat)
    (evOK : PRes Sid Auth → Ev → Prop) : Prop :=
  ∀ (s : St) x A b η r ev k rp k' v', SValid K cacheOK s → decode K s = some k →
    headOf (s .head) = some (b, η) →
    attOf (s (.att x)) = some A → statusOf (s (.ast x)) = some .active →
    StampOK K s b A.job.1 A.job.2 → Covers A r → rp.cre = A.job.1 → evOK r ev →
    BoundedP B r → Represents s r rp → CommitOf K k rp k' →
    verOf (s (.ver v')) = none → (∀ i, s (.node (v', i)) = none) →
    ∃ P, Answered (C.valQ (.worker x A.worker) r ev v') (runQ (C.valQ (.worker x A.worker) r ev v') s Q [])
        (some P) ∧
      (txCommit (.worker x A.worker) v' P).applies s = true ∧
      ∃ k'' : KSt, decode K ((txCommit (.worker x A.worker) v' P).apply s) = some k'' ∧
        CommitOf K k rp k''

/-- Completeness of dispatch: a live executor gets a draft from honest reads, whose objects are
    available (referenced) in the Store read. -/
def CtxComplete (K : KM) (C : Cf) (cacheOK : St → Prop) (Q : Nat) : Prop :=
  ∀ (s : St) k a u, SValid K cacheOK s → decode K s = some k → Live K k.M a u →
    ∃ D, Answered (C.ctxQ a) (runQ (C.ctxQ a) s Q []) (some D) ∧ ∀ o ∈ D.objs, 1 ≤ cnt (s (.rc o))

/-! ## Traces -/

section Traces
variable {I Msg Tag Key' Val' : Type} [DecidableEq I] [DecidableEq Key']

/-- A finite run from the initial state. -/
def Trace (D : System I Msg Tag Key' Val') : List (SysState D) → Prop
  | [] => False
  | [d] => d = SysState.init D
  | d' :: d :: rest => Step D d d' ∧ Trace D (d :: rest)

/-- An infinite run from the initial state; a stuttering step is allowed. -/
def Run (D : System I Msg Tag Key' Val') (f : Nat → SysState D) : Prop :=
  f 0 = SysState.init D ∧ ∀ n, Step D (f n) (f (n + 1)) ∨ f (n + 1) = f n

end Traces

/-! ## Obligations (E8.2) -/

section Obligations

set_option hygiene false in
local notation "K" => KP.model
set_option hygiene false in
local notation "R" => runtime C W U
set_option hygiene false in
local notation "SS" => SysState (runtime C W U)

/-- Every Worker result is admitted for the attempt it names (E4.6): a `Result` sent earlier in
    a run is admitted in every later Store of the run. A commit request can outlive the Engine
    incarnation that built it, so admission is stated along the run. In the checked modes
    `adm = ⊤` and this holds trivially. -/
def Admitted (C : Cf) (W : WId → RM) (U : UId → RM)
    (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop) : Prop :=
  ∀ (tr : List SS) d, Trace R tr → tr.head? = some d → ∀ k x r ev,
    (∃ d₁ ∈ tr, ⟨.mach (.worker k), .mach .engine, .msg (.result x r ev)⟩ ∈ d₁.n) →
    AdmitIn adm d.s (.worker x k) r ev

/-- E-T1: the Engine's Kernel instance satisfies the model contracts, for every parameter
    choice. -/
def E_T1 (KP : KParams Sid Auth) : Prop := ModelContracts K

/-- E-T1 (model): some parameter choice gives a valid genesis (K-A1 for `C_E`). Genesis needs
    two specifications, the boundary peer's and Root's, with different roles, so two distinct
    specification identifiers, and an authority value for their grants. -/
def E_T1_model (Sid Auth : Type) [DecidableEq Sid] [DecidableEq Auth] : Prop :=
  (∃ s₀ s₁ : Sid, s₀ ≠ s₁) → Nonempty Auth → ∃ KP : KParams Sid Auth, K_A1 KP.model

/-- E-T2: only the Engine changes the Store. -/
def E_T2 (C : Cf) (W : WId → RM) (U : UId → RM) : Prop :=
  ∀ d d' : SS, Step R d d' → d'.s = d.s ∨
    ∃ t T n₁ n₂, d.n = n₁ ++ ⟨.mach .engine, .store, .req t T⟩ :: n₂ ∧ d'.s = T.apply d.s

/-- E-T3: a committed version from an attempt answers a `Result` that the attempt's Worker
    sent; every `Execute` in flight carries the stored context of its attempt. -/
def E_T3 (C : Cf) (W : WId → RM) (U : UId → RM) : Prop :=
  (∀ (tr : List SS) d, Trace R tr → tr.head? = some d →
    ∀ v r x, verOf (d.s (.ver v)) = some r → r.origin = some x →
      ∃ A, attOf (d.s (.att x)) = some A ∧
        ∃ d₁ ∈ tr, ∃ rr ev, ⟨.mach (.worker A.worker), .mach .engine, .msg (.result x rr ev)⟩ ∈ d₁.n) ∧
  (∀ d : SS, System.Reach R d → ∀ k x c, ⟨.mach .engine, .mach (.worker k), .msg (.execute x c)⟩ ∈ d.n →
    ∃ A, attOf (d.s (.att x)) = some A ∧ A.worker = k ∧ A.ctx = c)

/-- E-T3 (content): under the contracts, the record of a version from attempt `x` carries the
    proposal of a `Result(x)` that `x`'s Worker sent earlier in the run (by `ValFaithful`). -/
def E_T3_record (KP : KParams Sid Auth) (C : Cf) (W : WId → RM) (U : UId → RM) (cacheOK : St → Prop)
    (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop) : Prop :=
  Contracts K C cacheOK adm → Admitted C W U adm →
  ∀ (tr : List SS) d, Trace R tr → tr.head? = some d →
    ∀ v r x, verOf (d.s (.ver v)) = some r → r.origin = some x →
      ∃ A rec, attOf (d.s (.att x)) = some A ∧ r.record = some rec ∧
        ∃ d₁ ∈ tr, ∃ ev, ⟨.mach (.worker A.worker), .mach .engine, .msg (.result x rec.r ev)⟩ ∈ d₁.n

/-- E-T4: Kernel refinement. Under the contracts, every step keeps the Store valid and projects
    to no Kernel step or to one. -/
def E_T4 (KP : KParams Sid Auth) (C : Cf) (W : WId → RM) (U : UId → RM) (cacheOK : St → Prop)
    (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop) : Prop :=
  Contracts K C cacheOK adm → Admitted C W U adm →
  ∀ d d' : SS, System.Reach R d → Step R d d' → SValid K cacheOK d.s →
    SValid K cacheOK d'.s ∧
    (decode K d'.s = decode K d.s ∨
     ∃ k k' : KSt, decode K d.s = some k ∧ decode K d'.s = some k' ∧ KStep K k k')

/-- E-T4 with K-A1 and K-C3: every reachable Store decodes to a valid Kernel state. -/
def E_T4_valid (KP : KParams Sid Auth) (C : Cf) (W : WId → RM) (U : UId → RM)
    (cacheOK : St → Prop) (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop) : Prop :=
  Contracts K C cacheOK adm → Admitted C W U adm → K_A1 K →
  ∀ d : SS, System.Reach R d → ∃ k : KSt, decode K d.s = some k ∧ Valid K k

/-- E-T5 (dispatch): a live executor whose Worker is up gets an active attempt. -/
def E_T5_dispatch (KP : KParams Sid Auth) (C : Cf) (W : WId → RM) (U : UId → RM)
    (cacheOK : St → Prop) (Q : Nat) : Prop :=
  CtxComplete K C cacheOK Q → CtxSound K C cacheOK →
  ∀ (d : SS) (k : KSt) a u wk, System.Reach R d → SValid K cacheOK d.s → decode K d.s = some k →
    Live K k.M a u → d.p (.worker wk) ≠ none → d.p .engine ≠ none →
    ∃ d' : SS, (System.machine R).Steps d d' ∧ ∃ x A, attOf (d'.s (.att x)) = some A ∧
      statusOf (d'.s (.ast x)) = some .active ∧ A.job.1 = a ∧ A.worker = wk

/-- E-T5 (commit): bounded realizability. An admissible Kernel commit with a bounded proposal,
    represented in the Store, from an active attempt whose context covers it and whose stamp is
    current, is realized by a run in which the attempt's Worker answers with it. -/
def E_T5 (KP : KParams Sid Auth) (C : Cf) (W : WId → RM) (U : UId → RM) (B Q : Nat)
    (cacheOK : St → Prop) (evOK : PRes Sid Auth → Ev → Prop) : Prop :=
  ValComplete K C cacheOK B Q evOK →
  ∀ (d : SS) (k : KSt) x A b η r rp k' ev, System.Reach R d → SValid K cacheOK d.s →
    decode K d.s = some k → headOf (d.s .head) = some (b, η) →
    attOf (d.s (.att x)) = some A → statusOf (d.s (.ast x)) = some .active →
    StampOK K d.s b A.job.1 A.job.2 → Covers A r → rp.cre = A.job.1 → evOK r ev →
    BoundedP B r → Represents d.s r rp → CommitOf K k rp k' →
    (∃ obs y, AnswersFrom (W A.worker) obs r ev ∧ d.p (.worker A.worker) = some y ∧
      obs y = .idle) → d.p .engine ≠ none →
    ∃ d' : SS, (System.machine R).Steps d d' ∧ ∃ k'' : KSt, decode K d'.s = some k'' ∧
      CommitOf K k rp k''

/-- E-T6: atomic commit. Under the contracts, every reachable Store is valid: no Store state
    represents a partial commit. -/
def E_T6 (KP : KParams Sid Auth) (C : Cf) (W : WId → RM) (U : UId → RM) (cacheOK : St → Prop)
    (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop) : Prop :=
  Contracts K C cacheOK adm → Admitted C W U adm →
  ∀ d : SS, System.Reach R d → SValid K cacheOK d.s

/-- E-T7: bounded commit. With bounded plans, every transaction the Engine has requested reads
    and writes at most `8 + 2L` keys. (Staging writes one object of any size; it is not a
    commit.) -/
def E_T7 (C : Cf) (W : WId → RM) (U : UId → RM) (Q L : Nat) : Prop :=
  ConfBounded C Q L →
  ∀ d : SS, System.Reach R d → ∀ t (T : TX),
    ⟨.mach .engine, .store, .req t T⟩ ∈ d.n → T.R.length + T.W.length ≤ 8 + 2 * L

/-- E-T8: fault isolation. Every fault leaves the Store unchanged. -/
def E_T8 (C : Cf) (W : WId → RM) (U : UId → RM) : Prop := ∀ d d' : SS, IsFault R d d' → d'.s = d.s

/-- E-T9: Engine replacement. A crashed Engine restarts at a new incarnation with every
    datum in the Store. -/
def E_T9 (C : Cf) (W : WId → RM) (U : UId → RM) : Prop :=
  ∀ d : SS, d.p .engine = none → ∃ d' : SS, Step R d d' ∧ d'.s = d.s ∧
    d'.p .engine = some (EState.init (d.inc .engine + 1))

/-- The body of E-T10: at most one version per attempt; along the head's chain, no job commits
    twice. A restore may make a job current again; that is not a duplicate. -/
def NoDuplicates (s : St) : Prop :=
  (∀ v w r r' x, verOf (s (.ver v)) = some r → verOf (s (.ver w)) = some r' →
    r.origin = some x → r'.origin = some x → v = w) ∧
  (∀ η l, headChain s = some (η, l) → (l.filterMap fun e => e.2.job).Nodup)

/-- E-T10: recovery safety, under the contracts. -/
def E_T10 (KP : KParams Sid Auth) (C : Cf) (W : WId → RM) (U : UId → RM) (cacheOK : St → Prop)
    (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop) : Prop :=
  Contracts K C cacheOK adm → Admitted C W U adm →
  ∀ d : SS, System.Reach R d → NoDuplicates d.s

/-- E-T11: input preservation, under the contracts. A commit leaves the payload of every
    endpoint whose channel its witness does not mention; and on an endpoint it reads once,
    `read p u v`, it takes exactly the selected `v` and leaves the rest `u`, the payload at
    commit time minus the selection, including what arrived while the computation ran. -/
def E_T11 (KP : KParams Sid Auth) (C : Cf) (W : WId → RM) (U : UId → RM) (cacheOK : St → Prop)
    (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop) : Prop :=
  Contracts K C cacheOK adm → Admitted C W U adm →
  ∀ (d d' : SS) (k k' : KSt), System.Reach R d → Step R d d' → decode K d.s = some k →
    decode K d'.s = some k' → Commit K k k' → ∀ rec ∈ k'.J.drop k.J.length,
      (∀ (p : Ref Id) v, p.chan ∉ rec.w.flatMap TStep.chans → (Payload k.M p v ↔ Payload k'.M p v)) ∧
      ∀ w₁ w₂ (p : Ref Id) u v, rec.w = w₁ ++ TStep.read p u v :: w₂ →
        p.chan ∉ (w₁ ++ w₂).flatMap TStep.chans → Payload k.M p (u + v) ∧ Payload k'.M p u

/-- E-T12: conditional recovery, as a possibility. From a reachable state, possibly after
    faults (the Engine may be crashed; attempts may be lost), where executor `a` is live and a
    Worker `wk` is up and idle: if the Indexer is complete and, for every draft it answers on
    the current Store, the Worker would answer with a result whose commit is admissible there
    (stamp current, covered by the context, bounded, with acceptable evidence), then some run
    commits a new record of `a`. Universal eventual progress under fairness is a stronger,
    separate obligation (E7.5). -/
def E_T12 (KP : KParams Sid Auth) (C : Cf) (W : WId → RM) (U : UId → RM) (B Q : Nat)
    (cacheOK : St → Prop) (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop)
    (evOK : PRes Sid Auth → Ev → Prop) : Prop :=
  Contracts K C cacheOK adm → CtxComplete K C cacheOK Q → ValComplete K C cacheOK B Q evOK →
  ∀ (d : SS) (k : KSt) a u wk b η, System.Reach R d → SValid K cacheOK d.s →
    decode K d.s = some k → headOf (d.s .head) = some (b, η) → Live K k.M a u →
    (∃ obs y, d.p (.worker wk) = some y ∧ obs y = .idle ∧
      ∀ D, Answered (C.ctxQ a) (runQ (C.ctxQ a) d.s Q []) (some D) →
        ∃ r ev rp k', AnswersFrom (W wk) obs r ev ∧ StampOK K d.s b a D.job.2 ∧
          Covers ⟨D.job, wk, D.ctx, D.objs⟩ r ∧ rp.cre = a ∧ evOK r ev ∧ BoundedP B r ∧
          Represents d.s r rp ∧ CommitOf K k rp k') →
    ∃ d' : SS, (System.machine R).Steps d d' ∧ ∃ k' : KSt, decode K d'.s = some k' ∧
      ∃ rec ∈ k'.J.drop k.J.length, rec.r.cre = a

/-- User isolation (E6.1): every pending validation for a User connection carries an
    association of that User. -/
def E_UserIso (C : Cf) (W : WId → RM) (U : UId → RM) : Prop :=
  ∀ (d : SS) (x : EState Sid Auth WId UId), System.Reach R d → d.p .engine = some x →
    ∀ e ∈ x.pend, ∀ l κ A seq inp r ev v' rs,
      e.2 = .val (.user l κ A seq inp) r ev v' rs ∨ (∃ P, e.2 = .commit (.user l κ A seq inp) r ev v' P) →
      A.user = l

/-- User output isolation (E6.1, E6.2): every `Deliver` to User `l` on connection `κ` carries
    an outbox entry of the endpoint of `κ`, an association of `l`, in a Store state of the run. -/
def E_UserOut (KP : KParams Sid Auth) (C : Cf) (W : WId → RM) (U : UId → RM) (cacheOK : St → Prop)
    (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop)
    (outbox : KSt → Ref Id → List (Nat × Blob)) : Prop :=
  Contracts K C cacheOK adm → BoundaryContracts K C cacheOK outbox → Admitted C W U adm →
  ∀ (tr : List SS) d, Trace R tr → tr.head? = some d →
    ∀ l κ seq b, ⟨.mach .engine, .mach (.user l), .msg (.deliver κ seq b)⟩ ∈ d.n →
      ∃ d₁ ∈ tr, ∃ A, assocOf (d₁.s (.assoc κ)) = some A ∧ A.user = l ∧
        ∃ d₀ ∈ tr, ∃ k, decode K d₀.s = some k ∧ (seq, b) ∈ outbox k A.p

/-- E4.6, trusted mode: Workers that keep their contracts and conform make every result in
    flight admitted by the conformance relation. -/
def E_Trusted (C : Cf) (W : WId → RM) (U : UId → RM)
    (conf : Ctx Sid Auth → PRes Sid Auth → Ev → Prop) : Prop :=
  (∀ k, ∃ obs, WorkerContract (W k) obs ∧ Conforming (W k) obs conf) → Admitted C W U conf

/-- Safety of the Runtime: only the Engine changes the Store; committed versions answer their
    Worker's results and contexts are the stored ones; every reachable Store is valid, every
    step projects to at most one Kernel step, and no job commits twice. -/
def SafeRuntime (KP : KParams Sid Auth) (C : Cf) (W : WId → RM) (U : UId → RM)
    (cacheOK : St → Prop) : Prop :=
  E_T2 C W U ∧ E_T3 C W U ∧
  ∀ d : SS, System.Reach R d →
    SValid K cacheOK d.s ∧ NoDuplicates d.s ∧
    ∀ d' : SS, Step R d d' →
      decode K d'.s = decode K d.s ∨
      ∃ k k' : KSt, decode K d.s = some k ∧ decode K d'.s = some k' ∧ KStep K k k'

/-- The main implication: under the Indexer contracts, Workers that keep their contracts give a
    safe Runtime. In the checked modes (`adm = ⊤`) `Admitted` is trivial; in the trusted mode
    it follows from `E_Trusted`. -/
def E_Main (KP : KParams Sid Auth) (C : Cf) (W : WId → RM) (U : UId → RM)
    (cacheOK : St → Prop) (adm : Ctx Sid Auth → PRes Sid Auth → Ev → Prop) : Prop :=
  Contracts K C cacheOK adm → Admitted C W U adm → WorkerContracts W → SafeRuntime KP C W U cacheOK

end Obligations

/-! ## Proved obligations -/

/-- E-T1: `enc` is injective for every parameter choice. -/
theorem e_T1 (KP : KParams Sid Auth) : E_T1 KP := enc_injective

/-- E-T2: only the Engine changes the Store. -/
theorem e_T2 (C : Cf) (W : WId → RM) (U : UId → RM) : E_T2 C W U := by
  intro d d' h
  rcases store_change h with h | ⟨i, t, T, n₁, n₂, hn, ha, hs⟩
  · exact .inl h
  · have : i = .engine := ha
    subst this
    exact .inr ⟨t, T, n₁, n₂, hn, hs⟩

/-- E-T8: every fault leaves the Store unchanged. -/
theorem e_T8 (C : Cf) (W : WId → RM) (U : UId → RM) : E_T8 C W U :=
  fun _ _ h => fault_store h

/-- In the checked modes (`adm = ⊤`) every result is admitted. -/
theorem admitted_checked (C : Cf) (W : WId → RM) (U : UId → RM) :
    Admitted C W U (fun _ _ _ => True) := by
  intro _ _ _ _ _ _ _ _ _ _ _
  trivial

/-- E-T9: a crashed Engine restarts at a new incarnation, with the Store intact. -/
theorem e_T9 (C : Cf) (W : WId → RM) (U : UId → RM) : E_T9 C W U := by
  intro d hd
  refine ⟨_, Step.restart hd, rfl, ?_⟩
  simp only [upd_same]
  rfl

end Entelia.Engine
