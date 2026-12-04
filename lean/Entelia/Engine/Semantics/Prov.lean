/-
  Entelia Engine — abstract semantics: where the Engine's requests and messages come from
  Source: `spec/engine.md` E10.4, E10.5 (A-T1, A-T4), E10.8 (S2).

  Along a run `tr` (newest state first), one invariant (`VJ`) follows everything the Engine
  holds or has emitted:
  - every Store response in the network or in the Engine's inbox is the restriction of a Store
    state of the run (`RunRead`);
  - every `Result(x, r, ev)` in the Engine's inbox was sent by its Worker in the run (`Sent`);
  - every pending validation or commit names an origin backed by a sent `Result`, or by the
    Engine's own proposal for a connection read in the run (`OSent`);
  - every request the Engine has emitted, in its outbox or in the network, comes with its
    provenance (`TP`): a commit with a Kernel state and token read in the run and a `chk` that
    gave the committed state for a sent result; a creation with a draft computed on a Kernel
    state read in the run; a restore with a `restore` computed on a state read in the run; or
    a plain transaction (read, fail, open, close);
  - every `Execute(x, c)` it has emitted to Worker `k` carries an attempt record of `k` with
    context `c` that some Store state of the run held (`ExecOK`);
  - every `Deliver(κ, seq, b)` it has emitted to User `l` is an outbox entry of the endpoint of
    an association of `l` on `κ`, at a Kernel state, both read in the run (`DelOK`); and every
    association it opens was admitted by the policy for its User (`TP.assoc`).
  It holds of every run, whatever the Workers, the Users and the faults do (`VJ.trace`). The
  invariant follows from the reductions alone, with no contract.
-/

import Entelia.Engine.Semantics.Contracts

set_option linter.unusedSectionVars false

namespace Entelia.Engine.Semantics

open Entelia.Foundation Entelia.Kernel Entelia.Engine

variable {Sid Auth WId UId : Type}
variable [DecidableEq Sid] [DecidableEq Auth] [DecidableEq WId] [DecidableEq UId]

/-! ## Traces -/

section Traces
variable {I Msg Tag Key' Val' : Type} [DecidableEq I] [DecidableEq Key']

/-- A finite run from the initial state, newest state first. -/
def Trace (D : System I Msg Tag Key' Val') : List (SysState D) → Prop
  | [] => False
  | [d] => d = SysState.init D
  | d' :: d :: rest => Step D d d' ∧ Trace D (d :: rest)

theorem Trace.tail {D : System I Msg Tag Key' Val'} {d : SysState D} {tr : List (SysState D)}
    (h : Trace D (d :: tr)) (hne : tr ≠ []) : Trace D tr := by
  cases tr with
  | nil => exact absurd rfl hne
  | cons d₁ rest => exact h.2

end Traces

theorem mem_drop_mid {α : Type} {a b : α} {l₁ l₂ : List α} (h : a ∈ l₁ ++ l₂) :
    a ∈ l₁ ++ b :: l₂ := by
  simp only [List.mem_append, List.mem_cons] at h ⊢
  rcases h with h | h
  · exact .inl h
  · exact .inr (.inr h)

section System
variable (C : Conf Sid Auth WId UId) (W : WId → RMachine Sid Auth WId UId)
  (U : UId → RMachine Sid Auth WId UId)

local notation "SS" => SysState (runtime C W U)
local notation "St" => AStore Sid Auth WId UId
local notation "TX" => Txn Key (Val Sid Auth WId UId)
local notation "ES" => EState Sid Auth WId UId
local notation "Entry" => Addr (Mid WId UId) × RContent Sid Auth WId UId

/-! ## Provenance predicates -/

/-- Read `ρ` restricts a Store state of run `tr`. -/
def RunRead (tr : List SS) (ρ : St) : Prop :=
  ∃ d₁ ∈ tr, ∀ k, ρ k ≠ none → ρ k = d₁.s k

/-- Along run `tr`, Worker `k` sent `Result(x, r, ev)` to the Engine. -/
def Sent (tr : List SS) (k : WId) (x : Id) (r : LRes Sid Auth) (ev : Ev) : Prop :=
  ∃ d₁ ∈ tr, ⟨.mach (.worker k), .mach .engine, .msg (.result x r ev)⟩ ∈ d₁.n

/-- Along run `tr`, User `l` sent message `m` to the Engine. -/
def USent (tr : List SS) (l : UId) (m : Msg Sid Auth) : Prop :=
  ∃ d₁ ∈ tr, ⟨.mach (.user l), .mach .engine, .msg m⟩ ∈ d₁.n

/-- Connection `κ` was read in the run as an operator connection of User `l`. -/
def OpRead (tr : List SS) (κ : Id) (l : UId) : Prop :=
  ∃ ρ, RunRead C W U tr ρ ∧ ∃ A : LAssoc UId, assocOf (ρ (.assoc κ)) = some A ∧ A.user = l ∧
    A.operator = true

/-- The origin of a validation is backed: a Worker's `Result` sent in the run, or the
    Engine's own proposal for a connection whose association of that User was read in the
    run. -/
def OSent (tr : List SS) : Origin WId UId → LRes Sid Auth → Ev → Prop
  | .worker x k, r, ev => Sent C W U tr k x r ev
  | .user l κ A seq input, r, _ =>
    (∃ ρ, RunRead C W U tr ρ ∧ assocOf (ρ (.assoc κ)) = some A) ∧ A.user = l ∧
    (if input then ∃ b, r = C.omegaIn A seq b else r = C.omegaAck A seq)

/-- Provenance of a transaction the Engine requests. -/
inductive TP (tr : List SS) : TX → Prop where
  | read (ks) : TP tr (readTx ks)
  | create {x : Id} {wk : WId} {ρ : St} {k : KSt Sid Auth} {a : CreRef} {D : Draft Sid Auth} :
      RunRead C W U tr ρ → kstOf (ρ .kst) = some k → C.ctx k a = some D →
      TP tr (txCreate x ⟨D.job, wk, D.ctx⟩)
  | commit {o : Origin WId UId} {τ : Nat × Nat} {k' : KSt Sid Auth} {ρ : St} {k : KSt Sid Auth}
      {r : LRes Sid Auth} {ev : Ev} :
      RunRead C W U tr ρ → kstOf (ρ .kst) = some k → tokOf (ρ .head) = some τ →
      originOK ρ o = true → allocCur C k o = true → C.chk k (originAtt ρ o) r ev = some k' →
      OSent C W U tr o r ev → TP tr (txCommit o τ k')
  | fail (x k) : TP tr (txFail x k)
  | assoc {κ : Id} {A : LAssoc UId} {cred : Blob} :
      C.admit A.user cred = some (A.p, A.χ, A.operator) → TP tr (txAssoc κ A)
  | close (κ l) : TP tr (txClose κ l)
  | restore {τ : Nat × Nat} {k' : KSt Sid Auth} {κ : Id} {l : UId} {ρ : St} {k : KSt Sid Auth}
      {i : Nat} :
      RunRead C W U tr ρ → kstOf (ρ .kst) = some k → tokOf (ρ .head) = some τ →
      C.restore k i = some k' → USent C W U tr l (.restore κ i) → OpRead C W U tr κ l →
      TP tr (txRestore τ k' κ l)

/-- An `Execute(x, c)` to Worker `k` carries an attempt record of `k` with context `c` held by
    a Store state of the run. -/
def ExecOK (tr : List SS) (k : WId) (x : Id) (c : LCtx Sid Auth) : Prop :=
  ∃ d₁ ∈ tr, ∃ A : LAtt Sid Auth WId, d₁.s (.att x) = some (.att A) ∧ A.worker = k ∧ A.ctx = c

/-- A `Deliver(κ, seq, b)` to User `l` is an entry of the outbox of the endpoint of an
    association of `l` on `κ`, in a Kernel state, both read in the run (at most `outB` of them
    per read). -/
def DelOK (tr : List SS) (l : UId) (κ : Id) (seq : Nat) (b : Blob) : Prop :=
  ∃ ρ, RunRead C W U tr ρ ∧ ∃ (A : LAssoc UId) (kk : KSt Sid Auth),
    assocOf (ρ (.assoc κ)) = some A ∧ A.user = l ∧ kstOf (ρ .kst) = some kk ∧
    C.allocOK kk A.p A.χ = true ∧ (seq, b) ∈ C.outbox kk A.p

/-- What the Engine may hold in its inbox. -/
def InOK (tr : List SS) : Entry → Prop
  | (.store, .resp _ (.ok ρ _)) => RunRead C W U tr ρ
  | (.mach (.worker k), .msg (.result x r ev)) => Sent C W U tr k x r ev
  | (.mach (.user l), .msg m) => USent C W U tr l m
  | _ => True

/-- What the Engine may emit. -/
def OutOK (tr : List SS) : Entry → Prop
  | (_, .req _ T) => TP C W U tr T
  | (.mach (.worker k), .msg (.execute x c)) => ExecOK C W U tr k x c
  | (.mach (.user l), .msg (.deliver κ seq b)) => DelOK C W U tr l κ seq b
  | _ => True

/-- What a pending purpose may carry. -/
def PdOK (tr : List SS) : Purpose Sid Auth WId UId → Prop
  | .val o r ev => OSent C W U tr o r ev
  | .commit o r ev => OSent C W U tr o r ev
  | .umsg l m => USent C W U tr l m
  | .restoreRd i κ l => USent C W U tr l (.restore κ i) ∧ OpRead C W U tr κ l
  | _ => True

/-- The Engine's state is consistent with run `tr`. -/
def EP (tr : List SS) (x : ES) : Prop :=
  (∀ e ∈ x.inbox, InOK C W U tr e) ∧ (∀ e ∈ x.out, OutOK C W U tr e) ∧
  ∀ n π, x.pend n = some π → PdOK C W U tr π

/-- The provenance invariant at state `d` of run `tr`. -/
def VJ (tr : List SS) (d : SS) : Prop :=
  (∀ x : ES, d.p .engine = some x → EP C W U tr x) ∧
  (∀ p ∈ d.n, p.src = .mach .engine → OutOK C W U tr (p.dst, p.body)) ∧
  (∀ p ∈ d.n, p.src = .store → ∀ t ρ b, p.body = .resp t (.ok ρ b) → RunRead C W U tr ρ)

/-! ## Monotonicity in the run -/

section Mono
variable {C W U} {tr : List (SysState (runtime C W U))} {d' : SysState (runtime C W U)}

theorem RunRead.mono {ρ : St} (h : RunRead C W U tr ρ) : RunRead C W U (d' :: tr) ρ := by
  obtain ⟨d₁, hd, h⟩ := h; exact ⟨d₁, List.mem_cons_of_mem _ hd, h⟩

theorem Sent.mono {k x r ev} (h : Sent C W U tr k x r ev) : Sent C W U (d' :: tr) k x r ev := by
  obtain ⟨d₁, hd, h⟩ := h; exact ⟨d₁, List.mem_cons_of_mem _ hd, h⟩

theorem OSent.mono {o : Origin WId UId} {r ev} (h : OSent C W U tr o r ev) :
    OSent C W U (d' :: tr) o r ev := by
  cases o with
  | worker x k => exact Sent.mono h
  | user l κ A seq input =>
    obtain ⟨⟨ρ, hρ, ha⟩, hl, hr⟩ := h
    exact ⟨⟨ρ, hρ.mono, ha⟩, hl, hr⟩

theorem USent.mono {l m} (h : USent C W U tr l m) : USent C W U (d' :: tr) l m := by
  obtain ⟨d₁, hd, h⟩ := h; exact ⟨d₁, List.mem_cons_of_mem _ hd, h⟩

theorem OpRead.mono {κ l} (h : OpRead C W U tr κ l) : OpRead C W U (d' :: tr) κ l := by
  obtain ⟨ρ, hρ, h⟩ := h; exact ⟨ρ, hρ.mono, h⟩

theorem TP.mono {T : TX} (h : TP C W U tr T) : TP C W U (d' :: tr) T := by
  cases h with
  | read ks => exact .read ks
  | create h1 h2 h3 => exact .create h1.mono h2 h3
  | commit h1 h2 h3 h4 h5 h6 h7 => exact .commit h1.mono h2 h3 h4 h5 h6 h7.mono
  | fail x k => exact .fail x k
  | assoc h => exact .assoc h
  | close κ l => exact .close κ l
  | restore h1 h2 h3 h4 h5 h6 => exact .restore h1.mono h2 h3 h4 (USent.mono h5) (OpRead.mono h6)

theorem DelOK.mono {l κ seq b} (h : DelOK C W U tr l κ seq b) : DelOK C W U (d' :: tr) l κ seq b := by
  obtain ⟨ρ, hρ, h⟩ := h; exact ⟨ρ, hρ.mono, h⟩

theorem ExecOK.mono {k x c} (h : ExecOK C W U tr k x c) : ExecOK C W U (d' :: tr) k x c := by
  obtain ⟨d₁, hd, h⟩ := h; exact ⟨d₁, List.mem_cons_of_mem _ hd, h⟩

theorem InOK.mono {e : Entry} (h : InOK C W U tr e) : InOK C W U (d' :: tr) e := by
  rcases e with ⟨a, c⟩
  cases a with
  | store =>
    cases c with
    | resp t r =>
      cases r with
      | ok ρ b => exact RunRead.mono h
      | denied => trivial
    | _ => trivial
  | mach i =>
    cases i with
    | worker k =>
      cases c with
      | msg m => cases m <;> first | trivial | exact Sent.mono h
      | _ => trivial
    | user l =>
      cases c with
      | msg m => exact USent.mono h
      | _ => trivial
    | engine => trivial

theorem OutOK.mono {e : Entry} (h : OutOK C W U tr e) : OutOK C W U (d' :: tr) e := by
  rcases e with ⟨a, c⟩
  cases c with
  | req t T => exact TP.mono h
  | resp t r => trivial
  | msg m =>
    cases a with
    | store => cases m <;> trivial
    | mach i =>
      cases i with
      | worker k => cases m <;> first | trivial | exact ExecOK.mono h
      | user l => cases m <;> first | trivial | exact DelOK.mono h
      | _ => cases m <;> trivial

theorem PdOK.mono {π : Purpose Sid Auth WId UId} (h : PdOK C W U tr π) : PdOK C W U (d' :: tr) π := by
  cases π <;> first | trivial | exact OSent.mono h | exact USent.mono h | exact ⟨h.1.mono, h.2.mono⟩

theorem EP.mono {x : ES} (h : EP C W U tr x) : EP C W U (d' :: tr) x :=
  ⟨fun e he => (h.1 e he).mono, fun e he => (h.2.1 e he).mono, fun n π hp => (h.2.2 n π hp).mono⟩

end Mono

/-! ## The Engine program keeps `EP` -/

section Program
variable {C W U} {tr : List (SysState (runtime C W U))} {x : EState Sid Auth WId UId}

theorem EP.req (h : EP C W U tr x) {π : Purpose Sid Auth WId UId} (hπ : PdOK C W U tr π)
    {T : TX} (hT : TP C W U tr T) : EP C W U tr (x.req π T) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro e he
    simp only [Semantics.EState.req, List.mem_cons] at he
    rcases he with rfl | he
    · exact hT
    · exact h.2.1 e he
  · intro n π' hp
    simp only [Semantics.EState.req] at hp
    split at hp
    · cases hp; exact hπ
    · exact h.2.2 n π' hp

theorem EP.say (h : EP C W U tr x) {j : Mid WId UId} {m : Msg Sid Auth}
    (hm : OutOK C W U tr (.mach j, .msg m)) : EP C W U tr (x.say j m) := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro e he
  simp only [Semantics.EState.say, List.mem_cons] at he
  rcases he with rfl | he
  · exact hm
  · exact h.2.1 e he

/-- Messages to a User other than `Deliver`, and to a Worker other than `Execute`, need no
    provenance. -/
theorem outOK_user {l : UId} {m : Msg Sid Auth} (hm : ∀ κ seq b, m ≠ .deliver κ seq b) :
    OutOK C W U tr (.mach (.user l), .msg m) := by
  cases m <;> first | trivial | exact absurd rfl (hm _ _ _)

theorem outOK_outcome {k : WId} {xid : Id} {o : Outcome} :
    OutOK C W U tr (.mach (.worker k), .msg (.outcome xid o)) := trivial

theorem EP.seq (h : EP C W U tr x) (n : Nat) : EP C W U tr { x with seq := n } := h

theorem EP.drop (h : EP C W U tr x) (t : Nat) : EP C W U tr (x.drop t) := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro n π hp
  simp only [Semantics.EState.drop] at hp
  split at hp
  · cases hp
  · exact h.2.2 n π hp

theorem EP.foldl_deliver (h : EP C W U tr x) (l : UId) (κ : Id) (es : List (Nat × Blob))
    (hes : ∀ e ∈ es, DelOK C W U tr l κ e.1 e.2) :
    EP C W U tr (es.foldl (fun x e => x.say (.user l) (.deliver κ e.1 e.2)) x) := by
  induction es generalizing x with
  | nil => exact h
  | cons e es ih =>
    exact ih (h.say (hes e (List.mem_cons_self ..))) (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))

theorem EP.startVal (h : EP C W U tr x) {o : Origin WId UId} {r ev}
    (ho : OSent C W U tr o r ev) : EP C W U tr (startVal x o r ev) :=
  h.req (π := .val o r ev) ho (.read _)

theorem EP.failOrigin (h : EP C W U tr x) (o : Origin WId UId) : EP C W U tr (failOrigin x o) := by
  cases o with
  | worker xid k => exact h.req (by trivial) (.read _)
  | user => exact h

theorem EP.okOrigin (h : EP C W U tr x) (o : Origin WId UId) : EP C W U tr (okOrigin x o) := by
  cases o with
  | worker xid k => exact h.say outOK_outcome
  | user l κ A seq input =>
    simp only [Semantics.okOrigin]
    split
    · exact h.say (outOK_user (fun _ _ _ h => by cases h))
    · exact h

/-- A read restricted from a state of the run that holds an attempt record: that state held
    it. -/
theorem RunRead.att {ρ : St} (h : RunRead C W U tr ρ) {xid : Id} {A : LAtt Sid Auth WId}
    (hA : attOf (ρ (.att xid)) = some A) : ∃ d₁ ∈ tr, d₁.s (.att xid) = some (.att A) := by
  obtain ⟨d₁, hd, hag⟩ := h
  have hv : ρ (.att xid) = some (.att A) := by
    unfold attOf at hA; split at hA <;> simp_all
  refine ⟨d₁, hd, ?_⟩
  rw [← hag _ (by rw [hv]; simp)]; exact hv

theorem EP.afterCommit (h : EP C W U tr x) {o : Origin WId UId} {r ev}
    (ho : OSent C W U tr o r ev) (applied : Bool) (ρ : St) :
    EP C W U tr (afterCommit x applied ρ o r ev) := by
  cases o <;> simp only [Semantics.afterCommit] <;> (repeat' split) <;>
    first | exact h.okOrigin _ | exact h.startVal ho | exact h.failOrigin _

theorem EP.respond (h : EP C W U tr x) {π : Purpose Sid Auth WId UId} (hπ : PdOK C W U tr π)
    {ρ : St} (hρ : RunRead C W U tr ρ) (applied : Bool) : EP C W U tr (respond C x π ρ applied) := by
  cases π with
  | start a k =>
    simp only [Semantics.respond, Semantics.EState.fresh]
    split
    · split
      · exact (h.seq _).req (by trivial) (.create hρ (by assumption) (by assumption))
      · exact h
    · exact h
  | create xid A =>
    simp only [Semantics.respond]; split
    · exact h.req (by trivial) (.read _)
    · exact h
  | resend xid =>
    simp only [Semantics.respond]
    split
    · rename_i A hA _
      obtain ⟨d₁, hd, hs⟩ := hρ.att hA
      exact h.say ⟨d₁, hd, A, hs, rfl, rfl⟩
    · exact h
  | val o r ev =>
    simp only [Semantics.respond, Semantics.onVal]
    split
    · rename_i kk τ hk hτ
      split
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        split
        · rename_i k' hc
          exact h.req (π := .commit o r ev) hπ (.commit hρ hk hτ hok.1 hok.2 hc hπ)
        · exact h.failOrigin o
      · exact h.failOrigin o
    · exact h
  | commit o r ev =>
    simp only [Semantics.respond]
    exact h.afterCommit hπ applied ρ
  | failRd xid k? =>
    simp only [Semantics.respond]
    split
    · split
      · exact h.req (by trivial) (.fail _ _)
      · split
        · exact h.say outOK_outcome
        · exact h
    · split
      · exact h.say outOK_outcome
      · exact h
  | failTx xid k =>
    simp only [Semantics.respond]; split
    · exact h.say outOK_outcome
    · exact h
  | uopen κ l =>
    simp only [Semantics.respond]; split
    · exact h.say (outOK_user (fun _ _ _ h => by cases h))
    · exact h
  | umsg l m =>
    simp only [Semantics.respond]
    split
    · exact h
    · rename_i κ _
      split
      · rename_i A hA
        split
        · rename_i hl
          split
          · exact h.startVal ⟨⟨ρ, hρ, hA⟩, hl, ⟨_, rfl⟩⟩
          · exact h.startVal ⟨⟨ρ, hρ, hA⟩, hl, rfl⟩
          · exact h.req (by trivial) (.close _ _)
          · split
            · rename_i κ' i hκ hop
              have hκ' : κ' = κ := by simpa using hκ
              subst hκ'
              exact h.req (π := .restoreRd i κ' l) ⟨hπ, ρ, hρ, A, hA, hl, hop⟩ (.read _)
            · exact h
          · exact h
        · exact h
      · exact h
  | restoreRd i κ l =>
    simp only [Semantics.respond]
    split
    · rename_i kk τ hk hτ
      split
      · rename_i k' hr
        exact h.req (by trivial) (.restore hρ hk hτ hr hπ.1 hπ.2)
      · exact h
    · exact h
  | restoreTx => exact h
  | out κ =>
    simp only [Semantics.respond]
    split
    · rename_i A kk hA hk
      split
      · rename_i hal
        exact h.foldl_deliver _ _ _ (fun e he =>
          ⟨ρ, hρ, A, kk, hA, rfl, hk, hal, List.mem_of_mem_take he⟩)
      · exact h
    · exact h
  | close => exact h
  | eclose κ =>
    simp only [Semantics.respond]; split
    · exact h.req (by trivial) (.close _ _)
    · exact h
  | ecloseTx κ l =>
    simp only [Semantics.respond]; split
    · exact h.say (outOK_user (fun _ _ _ h => by cases h))
    · exact h

theorem EP.handle (h : EP C W U tr x) (hne : tr ≠ []) {e : Entry} (he : InOK C W U tr e) :
    EP C W U tr (handle C x e) := by
  rcases e with ⟨a, c⟩
  cases a with
  | store =>
    cases c with
    | resp t res =>
      simp only [Semantics.handle]
      split
      · rename_i π x1 hp
        have h1 : EP C W U tr x1 ∧ PdOK C W U tr π := by
          unfold Semantics.takePend at hp
          split at hp
          · split at hp
            · rename_i π' hπ'; cases hp; exact ⟨h.drop _, h.2.2 _ _ hπ'⟩
            · cases hp
          · cases hp
        cases res with
        | ok ρ b => exact h1.1.respond h1.2 he b
        | denied =>
          obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil tr hne
          exact h1.1.respond h1.2 ⟨d₀, hd₀, fun k hk => absurd rfl hk⟩ false
      · exact h
    | _ => exact h
  | mach i =>
    cases c with
    | msg m =>
      cases i with
      | engine => exact h
      | worker k =>
        cases m <;> simp only [Semantics.handle]
        all_goals first
          | exact h
          | exact h.startVal he
          | exact h.req (by trivial) (.read _)
      | user l =>
        cases m <;> simp only [Semantics.handle, Semantics.EState.fresh]
        all_goals first
          | exact h
          | exact h.req (π := .umsg l _) he (.read _)
          | (split
             · rename_i p χ op hadm
               exact (h.seq _).req (by trivial) (.assoc (A := ⟨l, p, χ, op⟩) hadm)
             · exact h)
    | _ => cases i <;> exact h

theorem EP.act (h : EP C W U tr x) (ch : Choice WId) : EP C W U tr (act x ch) := by
  cases ch with
  | recover t =>
    simp only [Semantics.act]
    split
    · rename_i π hp
      split
      · exact (h.drop t).startVal (h.2.2 t _ hp)
      · exact h.drop t
    · exact h
  | _ => exact h.req (by trivial) (.read _)

theorem EP.init (ι : Nat) : EP C W U tr (EState.init ι) :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

end Program

/-! ## The invariant along a run -/

theorem VJ.step {tr : List (SysState (runtime C W U))} {d d' : SysState (runtime C W U)} (hdt : d ∈ tr) (h : VJ C W U tr d)
    (hst : Step (runtime C W U) d d') : VJ C W U (d' :: tr) d' := by
  obtain ⟨he, hn, hr⟩ := h
  have hne : tr ≠ [] := List.ne_nil_of_mem hdt
  -- Everything carried over to the longer run.
  have he' : ∀ x : ES, d.p .engine = some x → EP C W U (d' :: tr) x := fun x hx => (he x hx).mono
  have hn' : ∀ p ∈ d.n, p.src = .mach .engine → OutOK C W U (d' :: tr) (p.dst, p.body) :=
    fun p hp hs => (hn p hp hs).mono
  have hr' : ∀ p ∈ d.n, p.src = .store → ∀ t ρ b, p.body = .resp t (.ok ρ b) →
      RunRead C W U (d' :: tr) ρ := fun p hp hs t ρ b hb => (hr p hp hs t ρ b hb).mono
  have hdt' : d ∈ d' :: tr := List.mem_cons_of_mem _ hdt
  cases hst with
  | @«local» i x x' hx ht =>
    refine ⟨?_, hn', hr'⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi
      dsimp only at hy; rw [upd_same] at hy; cases hy
      have hx' := he' x hx
      rcases ht with ⟨i₁, e, i₂, hin, rfl⟩ | ⟨ch, rfl⟩
      · refine EP.handle (x := { x with inbox := i₁ ++ i₂ })
          ⟨fun e' he' => hx'.1 e' (by rw [hin]; exact mem_drop_mid he'), hx'.2.1, hx'.2.2⟩
          (List.cons_ne_nil _ _) (hx'.1 e (by rw [hin]; simp))
      · exact hx'.act ch
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he' y hy
  | @send i x x' a c hx ht =>
    by_cases hi : Mid.engine = i
    · subst hi
      obtain ⟨o₁, o₂, hout, rfl⟩ := ht
      have hx' := he' x hx
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        dsimp only at hy; rw [upd_same] at hy; cases hy
        exact ⟨hx'.1, fun e' h' => hx'.2.1 e' (by rw [hout]; exact mem_drop_mid h'), hx'.2.2⟩
      · intro p hp hs
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hx'.2.1 (a, c) (by rw [hout]; simp)
        · exact hn' p hp hs
      · intro p hp hs
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hs
        · exact hr' p hp hs
    · refine ⟨?_, ?_, ?_⟩
      · intro y hy; dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he' y hy
      · intro p hp hs
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact absurd (Addr.mach.inj hs) (Ne.symm hi)
        · exact hn' p hp hs
      · intro p hp hs
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases hs
        · exact hr' p hp hs
  | @recv j y y' a c n₁ n₂ hnet hy ht =>
    refine ⟨?_, fun p hp => hn' p (by rw [hnet]; exact mem_drop_mid hp),
      fun p hp => hr' p (by rw [hnet]; exact mem_drop_mid hp)⟩
    intro z hz
    by_cases hj : Mid.engine = j
    · subst hj
      dsimp only at hz; rw [upd_same] at hz; cases hz
      subst ht
      have hy' := he' y hy
      have hpk : (⟨a, .mach .engine, c⟩ : Packet _ _ _ _ _) ∈ d.n := by rw [hnet]; simp
      refine ⟨?_, hy'.2.1, hy'.2.2⟩
      intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hy'.1 e he
      · -- The received packet.
        cases a with
        | store =>
          cases c with
          | resp t res =>
            cases res with
            | ok ρ b => exact hr' _ hpk rfl t ρ b rfl
            | denied => trivial
          | _ => trivial
        | mach i =>
          cases i with
          | worker k =>
            cases c with
            | msg m =>
              cases m <;> first | trivial | exact ⟨d, hdt', hpk⟩
            | _ => trivial
          | user l =>
            cases c with
            | msg m => exact ⟨d, hdt', hpk⟩
            | _ => trivial
          | _ => trivial
    · dsimp only at hz; rw [upd_ne _ _ hj] at hz; exact he' z hz
  | @store i t T n₁ n₂ hnet ha =>
    refine ⟨he', ?_, ?_⟩
    · intro p hp hs
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · cases hs
      · exact hn' p (by rw [hnet]; exact mem_drop_mid hp) hs
    · intro p hp hs t' ρ b hb
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp only [Txn.resp, Content.resp.injEq, Resp.ok.injEq] at hb
        obtain ⟨-, rfl, -⟩ := hb
        exact ⟨d, hdt', fun k hk => by simp only [restrict] at hk ⊢; split <;> simp_all⟩
      · exact hr' p (by rw [hnet]; exact mem_drop_mid hp) hs t' ρ b hb
  | @denied i t T n₁ n₂ hnet _ =>
    refine ⟨he', ?_, ?_⟩
    · intro p hp hs
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · cases hs
      · exact hn' p (by rw [hnet]; exact mem_drop_mid hp) hs
    · intro p hp hs t' ρ b hb
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · cases hb
      · exact hr' p (by rw [hnet]; exact mem_drop_mid hp) hs t' ρ b hb
  | @loss m n₁ n₂ hnet =>
    exact ⟨he', fun p hp => hn' p (by rw [hnet]; exact mem_drop_mid hp),
      fun p hp => hr' p (by rw [hnet]; exact mem_drop_mid hp)⟩
  | @dup m n₁ n₂ hnet =>
    refine ⟨he', ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hn' _ (by rw [hnet]; simp)
      · exact hn' p hp
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hr' _ (by rw [hnet]; simp)
      · exact hr' p hp
  | @crash i x hx =>
    refine ⟨?_, hn', hr'⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi; dsimp only at hy; rw [upd_same] at hy; cases hy
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he' y hy
  | @restart i hx =>
    refine ⟨?_, hn', hr'⟩
    intro y hy
    by_cases hi : Mid.engine = i
    · subst hi; dsimp only at hy; rw [upd_same] at hy; cases hy; exact EP.init _
    · dsimp only at hy; rw [upd_ne _ _ hi] at hy; exact he' y hy

/-- `VJ` holds at the last state of every run. -/
theorem VJ.trace : ∀ (tr : List (SysState (runtime C W U))) (d : SysState (runtime C W U)),
    Trace (runtime C W U) (d :: tr) → VJ C W U (d :: tr) d
  | [], d, h => by
    simp only [Trace] at h; subst h
    refine ⟨?_, fun _ h => (by cases h), fun _ h => (by cases h)⟩
    intro x hx; simp only [SysState.init] at hx; cases hx; exact EP.init 0
  | d₁ :: tr, d, h => (VJ.trace tr d₁ h.2).step C W U (List.mem_cons_self) h.1

end System

end Entelia.Engine.Semantics
