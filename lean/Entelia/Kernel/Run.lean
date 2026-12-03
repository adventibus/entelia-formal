/-
  Entelia Kernel — a concrete lifecycle run (K-B5)
  Source: `spec/kernel.md` K8.2 (K-B5).

  In the concrete model of `Model.lean`, one run from `k₀`:

    1  ω   requests a server registered under name 0          (ord, request via the boundary)
    2  ω   issues the server's grant                          (issue)
    3  ρ   provides the server B, registering name 0          (prov, RegisterNew)
    4  ω   requests a client                                   (ord)
    5  ω   issues the client's grant                           (issue)
    6  ρ   provides the client A                               (prov)
    7  A   requests a binding to name 0                        (ord, request via its control link)
    8  ρ   binds A to B over a new channel f                   (bind)
    9  A   writes data to B over f                             (ord)
    10 B   reads the data into its state                       (ord, selected input)
    11 B   hands its end of f to A                             (move, Transfer)
    12 A   closes f                                            (close)
    13 B   terminates; Root drains its control link and drops name 0  (term)
    —      restore to the journal prefix of length 12

  The restore brings back B with the data it received, its control link and Root's registry
  entry for name 0 (`restore_recovers`).

  Labels: occurrences ω = 0, ρ = 1, B = 2, A = 3; channels boundary = 0, B's control link 1,
  A's control link 2, f = 3. Everything is in generation 0 until the restore.
-/

import Entelia.Kernel.Model

namespace Entelia.Kernel.Model

open Entelia.Foundation Entelia.Kernel

abbrev KSt := KState Nat Nat Data SpecId AuthV Nat
abbrev Res := Result Nat SpecId AuthV Nat Data
abbrev Step := TStep Nat Nat Data
abbrev Gam := Gamma Nat SpecId Nat Data

/-- The state after committing `rp` with witness `w` and record data `γ`. -/
def next (k : KSt) (rp : Res) (w : List Step) (γ : Gam) : KSt :=
  ⟨applyPath k.M w, k.J ++ [⟨k.gen, inst K k rp, w, γ⟩], k.gen⟩

theorem commitOf_next {k : KSt} {rp : Res} {a : Nat} {d : Env} {w : List Step} {γ : Gam}
    (hg : GenAdm K k (inst K k rp) a d) (ha : AdmKind K k (inst K k rp) a d)
    (hr : Realize K k (inst K k rp) a d w) (hl : LegalPath K.ℓ k.M w)
    (ho : RecOK K k (inst K k rp) d w γ) : CommitOf K k rp (next k rp w γ) :=
  CommitOf.mk hg ha hr hl ho

theorem next_J (k : KSt) (rp : Res) (w : List Step) (γ : Gam) :
    (next k rp w γ).J = k.J ++ [⟨k.gen, inst K k rp, w, γ⟩] := rfl

theorem next_gen (k : KSt) (rp : Res) (w : List Step) (γ : Gam) :
    (next k rp w γ).gen = k.gen := rfl

/-- Facts about records after index `i` follow from facts about the dropped suffix. -/
theorem later_of_drop {J : List (Record Nat Nat SpecId AuthV Nat Data)} {i : Nat}
    {P : Record Nat Nat SpecId AuthV Nat Data → Prop} (h : ∀ rec ∈ J.drop (i + 1), P rec) :
    ∀ j rec, i < j → J[j]? = some rec → P rec := by
  intro j rec hij hj
  apply h
  rw [List.mem_iff_getElem?]
  refine ⟨j - (i + 1), ?_⟩
  rw [List.getElem?_drop, show i + 1 + (j - (i + 1)) = j by omega]
  exact hj

abbrev Rec := Record Nat Nat SpecId AuthV Nat Data

theorem notRevoked_of {J : List Rec} (h : ∀ rec ∈ J, ∀ g, rec.r.kind ≠ .revoke g) (g : EventRef) :
    ¬ Revoked J g := fun ⟨rec, hm, hk⟩ => h rec hm g hk

theorem notOutcome_of {J : List Rec} {rq : EventRef}
    (h : ∀ rec ∈ J, ¬ rec.r.kind.resolves rq) : ¬ HasOutcome J rq :=
  fun ⟨rec, hm, hr⟩ => h rec hm hr

theorem notAttributed_of {J : List Rec} {g : EventRef}
    (h : ∀ rec ∈ J, ∀ rq b0, rec.r.kind ≠ .prov rq g b0) (cre : CreRef) : ¬ Attributed J g cre :=
  fun ⟨_, rec, rq, b0, hi, hk, _⟩ => h rec (List.mem_of_getElem? hi) rq b0 hk

theorem notProtected_of {k : KSt} {e : Nat} (he : e ≠ 0)
    (h : ∀ rec ∈ k.J, (Tag.control, e) ∉ rec.γ.chans) : ¬ Protected K k e := by
  rintro (h0 | ⟨cre, r, hr, ⟨i, rec, hi, -, hmem, -⟩, -⟩)
  · exact he h0
  · cases cre with
    | genesis j => cases hr
    | event r0 =>
      simp only [ctlRef, Option.some.injEq] at hr
      subst hr
      exact h rec (List.mem_of_getElem? hi) hmem

/-- The channel set after one step. -/
def Lstep (L : FinSet Nat) : Step → FinSet Nat
  | .spawn _ _ _ e _ => L.insert e
  | .dup _ _ _ f _ => L.insert f
  | .redc e => L.erase e
  | _ => L

theorem L_apply (M : RawState4 Nat Nat Data) (t : Step) : (apply M t).1.L = Lstep M.1.L t := by
  cases t with
  | comp => rfl
  | write p d v => simp only [apply]; split <;> rfl
  | read p u v =>
    simp only [apply]
    split
    · split <;> rfl
    · rfl
  | spawn a b v e σ => cases σ <;> rfl
  | dup a b q f σ => cases σ <;> rfl
  | xfer p q b => simp only [apply]; split <;> rfl
  | redc e => rfl
  | rede a => rfl

theorem L_applyPath (M : RawState4 Nat Nat Data) (w : List Step) :
    (applyPath M w).1.L = w.foldl Lstep M.1.L := by
  induction w generalizing M with
  | nil => rfl
  | cons t w ih => simp only [applyPath, List.foldl, ih, L_apply]

/-! ## Data equalities -/

theorem data_ext {f g : Data} (h : ∀ i, f i = g i) : f = g := funext h

/-- Close a payload equality `x = y` or `some x = some y` by pointwise arithmetic; the
    identifiers name output lists to unfold. -/
syntax "data_eq" (" [" ident,* "]")? : tactic
macro_rules
  | `(tactic| data_eq) => `(tactic| data_eq [])
  | `(tactic| data_eq [$ids,*]) => `(tactic| first
    | rfl
    | (refine congrArg some (funext fun i => ?_)
       simp only [Data.add_apply, Data.zero_apply, outSum, List.foldr, $[$ids:ident],*]; omega)
    | (funext i
       simp only [Data.add_apply, Data.zero_apply, outSum, List.foldr, $[$ids:ident],*]; omega))

/-! ## References and envelopes -/

def rq1 : EventRef := ⟨0, 1, .request⟩
def g2 : EventRef := ⟨0, 2, .issuance⟩
def creB : CreRef := .event ⟨0, 3, .creation⟩
def reg3 : EventRef := ⟨0, 3, .registration⟩
def rq4 : EventRef := ⟨0, 4, .request⟩
def g5 : EventRef := ⟨0, 5, .issuance⟩
def creA : CreRef := .event ⟨0, 6, .creation⟩
def rq7 : EventRef := ⟨0, 7, .request⟩

/-- The data A sends to B. -/
def payload : Data := msg 9 42 0

def opB : ReqOp SpecId Nat Data := .provide .server 0 false (some 0)
def opA : ReqOp SpecId Nat Data := .provide .client 0 false none
def opBind : ReqOp SpecId Nat Data := .bind 0 reg3

def dB : Env := ⟨.server, .member, creB, 0⟩
def dA : Env := ⟨.client, .member, creA, 0⟩
/-- Root after registering name 0. -/
def dρ1 : Env := { dρ with b := regOne 0 ⟨0, 3, .creation⟩ reg3 }
/-- B after receiving the data. -/
def dB1 : Env := { dB with b := payload }

/-! ## Commit 1: ω requests the server -/

def k0 : KSt := K.init

def rp1 : Res := ⟨.omega, [], 0, [], .ord (some ⟨some ⟨0, .pos⟩, opB⟩)⟩
def W1 : IO Nat Data := [(⟨0, .pos⟩, msg 1 0 1)]
def w1 : List Step := [.comp 0 (enc dω + outSum W1)] ++ writesFrom (enc dω) W1
def γ1 : Gam := ⟨[.omega], [], some ⟨.omega, .rho, opB⟩⟩
def k1 : KSt := next k0 rp1 w1 γ1

theorem commit1 : CommitOf K k0 rp1 k1 := by
  apply commitOf_next (a := 0) (d := dω)
  · refine ⟨rfl, rfl, List.nodup_nil, by simp [inst, rp1], by simp [inst, rp1], trivial, trivial,
      fun h => absurd h (by decide)⟩
  · refine ⟨⟨.genesis 0, .operator, Or.inl ⟨0, rfl, rfl⟩, trivial, trivial⟩, ?_⟩
    intro decl h p hp
    cases h; cases hp
    exact ⟨by decide, rfl⟩
  · exact ⟨W1, ⟨[], .nil, rfl⟩, rfl⟩
  · refine ⟨⟨_, rfl, trivial⟩, ⟨by decide, ?_⟩, trivial⟩
    data_eq
  · exact ⟨rfl, ⟨.rho, rfl, Or.inr ⟨_, 1, rfl, ⟨by decide, rfl⟩, ⟨dρ, rfl, rfl⟩⟩⟩, rfl⟩

/-! ## Commit 2: ω issues the server's grant -/

def rp2 : Res := ⟨.omega, [], 0, [], .issue (.request rq1 .server) .member⟩
def w2 : List Step := [.comp 0 (enc dω + outSum ([] : IO Nat Data))]
def γ2 : Gam := ⟨[.omega], [], none⟩
def k2 : KSt := next k1 rp2 w2 γ2

theorem J_k1 : k1.J = [⟨0, rp1, w1, γ1⟩] := rfl
theorem J_k2 : k2.J = [⟨0, rp1, w1, γ1⟩, ⟨0, rp2, w2, γ2⟩] := rfl

theorem commit2 : CommitOf K k1 rp2 k2 := by
  apply commitOf_next (a := 0) (d := dω)
  · refine ⟨rfl, rfl, List.nodup_nil, by simp [inst, rp2], by simp [inst, rp2], trivial, trivial,
      fun h => absurd h (by decide)⟩
  · refine ⟨rfl, Or.inl (List.mem_singleton.mpr rfl), ?_, ⟨.omega, .rho, opB⟩, 0, false, some 0,
      ⟨0, _, rfl, rfl, rfl⟩, rfl⟩
    rintro ⟨rec, hmem, hres⟩
    rw [J_k1, List.mem_singleton] at hmem
    subst hmem
    exact hres
  · exact ⟨[], .nil, rfl⟩
  · exact ⟨⟨_, rfl, trivial⟩, trivial⟩
  · exact ⟨rfl, rfl, rfl⟩

/-! ## Commit 3: ρ provides the server B and registers name 0 -/

def rp3 : Res := ⟨.rho, [], dρ1.b, [], .prov rq1 g2 0⟩
def W3 : IO Nat Data := [(⟨0, .neg⟩, msg 2 0 1)]
def w3 : List Step :=
  [.comp 1 (enc dρ1 + enc dB), .spawn 1 2 (enc dB) 1 .pos, .comp 1 (enc dρ1 + outSum W3)] ++
    writesFrom (enc dρ1) W3
def γ3 : Gam := ⟨[.rho, .omega, creB], [(.control, 1)], none⟩
def k3 : KSt := next k2 rp3 w3 γ3

theorem J_k3 : k3.J = [⟨0, rp1, w1, γ1⟩, ⟨0, rp2, w2, γ2⟩, ⟨0, rp3, w3, γ3⟩] := rfl

theorem authOmega (k : KSt) (x : Action SpecId Nat) : Authorized K k.J .omega x :=
  ⟨.genesis 0, .operator, Or.inl ⟨0, rfl, rfl⟩, trivial, trivial⟩

theorem authRho (k : KSt) (x : Action SpecId Nat) : Authorized K k.J .rho x :=
  ⟨.genesis 1, .operator, Or.inl ⟨1, rfl, rfl⟩, trivial, trivial⟩

theorem regOne_other (cre reg : EventRef) {n : Nat} (hn : n ≠ 0) :
    registry (regOne 0 cre reg) n = none := by
  have h1 : 5 * n ≠ 0 := by omega
  have h2 : 5 * n ≠ 1 := by omega
  have h3 : 5 * n ≠ 2 := by omega
  have h4 : 5 * n ≠ 3 := by omega
  have h5 : 5 * n ≠ 4 := by omega
  simp [registry, regOne, h1, h2, h3, h4, h5]

theorem commit3 : CommitOf K k2 rp3 k3 := by
  apply commitOf_next (a := 1) (d := dρ)
  · refine ⟨rfl, rfl, List.nodup_nil, by simp [inst, rp3], by simp [inst, rp3], trivial, trivial,
      fun _ h => absurd trivial h⟩
  · refine ⟨Or.inl rfl, ?_, ⟨.omega, .rho, opB⟩, .server, 0, false, some 0, .member,
      ⟨0, _, rfl, rfl, rfl⟩, rfl, rfl, authOmega _ _, authRho _ _, ⟨⟨1, _, rfl, rfl, rfl⟩, ?_, ?_⟩,
      trivial, trivial, fun h => h, fun _ => ⟨rfl, authOmega _ _⟩, ?_, (fun h => by cases h),
      ⟨1, ⟨dρ, rfl, rfl⟩, Or.inl rfl⟩, 0, ⟨dω, rfl, rfl⟩,
      fun _ => ⟨⟨0, .neg⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩⟩
    · rintro ⟨rec, hmem, hres⟩
      rw [J_k2] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> exact hres
    · rintro cre ⟨i, rec, rq, b0, h, hk, -⟩
      have hmem := List.mem_of_getElem? h
      rw [J_k2] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> cases hk
    · rintro ⟨rec, hmem, hk⟩
      rw [J_k2] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> cases hk
    · intro n hn
      cases hn
      exact ⟨rfl, authOmega _ _, rfl, rfl, fun n' hn' => regOne_other _ _ hn'⟩
  · refine ⟨⟨.omega, .rho, opB⟩, .server, 0, false, some 0, .member, 0, 1, 2, 1, .pos, [], W3,
      [], [], [], ⟨0, _, rfl, rfl, rfl⟩, rfl, ⟨1, _, rfl, rfl, rfl⟩, ⟨dω, rfl, rfl⟩,
      ⟨dρ, rfl, rfl⟩, .nil, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩,
      Or.inr ⟨⟨0, .neg⟩, by decide, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, rfl⟩, rfl⟩
  · refine ⟨⟨_, rfl, trivial⟩, ⟨enc dρ1, rfl, by decide, by decide⟩, ⟨_, rfl, trivial⟩,
      ⟨by decide, ?_⟩, trivial⟩
    data_eq
  · exact ⟨rfl, rfl, ⟨.omega, .rho, opB⟩, ⟨0, _, rfl, rfl, rfl⟩, rfl⟩

/-! ## Commit 4: ω requests the client -/

def rp4 : Res := ⟨.omega, [], 0, [], .ord (some ⟨some ⟨0, .pos⟩, opA⟩)⟩
def W4 : IO Nat Data := [(⟨0, .pos⟩, msg 1 0 4)]
def w4 : List Step := [.comp 0 (enc dω + outSum W4)] ++ writesFrom (enc dω) W4
def γ4 : Gam := ⟨[.omega], [], some ⟨.omega, .rho, opA⟩⟩
def k4 : KSt := next k3 rp4 w4 γ4

theorem J_k4 : k4.J = [⟨0, rp1, w1, γ1⟩, ⟨0, rp2, w2, γ2⟩, ⟨0, rp3, w3, γ3⟩, ⟨0, rp4, w4, γ4⟩] := rfl

theorem commit4 : CommitOf K k3 rp4 k4 := by
  apply commitOf_next (a := 0) (d := dω)
  · refine ⟨rfl, rfl, List.nodup_nil, by simp [inst, rp4], by simp [inst, rp4], trivial, trivial,
      fun h => absurd h (by decide)⟩
  · refine ⟨authOmega _ _, ?_⟩
    intro decl h p hp
    cases h; cases hp
    exact ⟨by decide, rfl⟩
  · exact ⟨W4, ⟨[], .nil, rfl⟩, rfl⟩
  · refine ⟨⟨_, rfl, trivial⟩, ⟨by decide, ?_⟩, trivial⟩
    data_eq
  · exact ⟨rfl, ⟨.rho, rfl, Or.inr ⟨_, 1, rfl, ⟨by decide, rfl⟩, ⟨dρ1, rfl, rfl⟩⟩⟩, rfl⟩

/-! ## Commit 5: ω issues the client's grant -/

def rp5 : Res := ⟨.omega, [], 0, [], .issue (.request rq4 .client) .member⟩
def w5 : List Step := [.comp 0 (enc dω + outSum ([] : IO Nat Data))]
def γ5 : Gam := ⟨[.omega], [], none⟩
def k5 : KSt := next k4 rp5 w5 γ5

theorem J_k5 : k5.J = [⟨0, rp1, w1, γ1⟩, ⟨0, rp2, w2, γ2⟩, ⟨0, rp3, w3, γ3⟩, ⟨0, rp4, w4, γ4⟩,
    ⟨0, rp5, w5, γ5⟩] := rfl

theorem commit5 : CommitOf K k4 rp5 k5 := by
  apply commitOf_next (a := 0) (d := dω)
  · refine ⟨rfl, rfl, List.nodup_nil, by simp [inst, rp5], by simp [inst, rp5], trivial, trivial,
      fun h => absurd h (by decide)⟩
  · refine ⟨rfl, Or.inl (List.mem_singleton.mpr rfl), ?_, ⟨.omega, .rho, opA⟩, 0, false, none,
      ⟨3, _, rfl, rfl, rfl⟩, rfl⟩
    apply notOutcome_of
    rw [J_k4]
    simp [rp1, rp2, rp3, rp4, Kind.resolves, rq1, rq4]
  · exact ⟨[], .nil, rfl⟩
  · exact ⟨⟨_, rfl, trivial⟩, trivial⟩
  · exact ⟨rfl, rfl, rfl⟩

/-! ## Commit 6: ρ provides the client A -/

def rp6 : Res := ⟨.rho, [], dρ1.b, [], .prov rq4 g5 0⟩
def W6 : IO Nat Data := [(⟨0, .neg⟩, msg 2 0 4)]
def w6 : List Step :=
  [.comp 1 (enc dρ1 + enc dA), .spawn 1 3 (enc dA) 2 .pos, .comp 1 (enc dρ1 + outSum W6)] ++
    writesFrom (enc dρ1) W6
def γ6 : Gam := ⟨[.rho, .omega, creA], [(.control, 2)], none⟩
def k6 : KSt := next k5 rp6 w6 γ6

theorem J_k6 : k6.J = [⟨0, rp1, w1, γ1⟩, ⟨0, rp2, w2, γ2⟩, ⟨0, rp3, w3, γ3⟩, ⟨0, rp4, w4, γ4⟩,
    ⟨0, rp5, w5, γ5⟩, ⟨0, rp6, w6, γ6⟩] := rfl

theorem commit6 : CommitOf K k5 rp6 k6 := by
  apply commitOf_next (a := 1) (d := dρ1)
  · refine ⟨rfl, rfl, List.nodup_nil, by simp [inst, rp6], by simp [inst, rp6], trivial, trivial,
      fun _ h => absurd trivial h⟩
  · refine ⟨Or.inl rfl, ?_, ⟨.omega, .rho, opA⟩, .client, 0, false, none, .member,
      ⟨3, _, rfl, rfl, rfl⟩, rfl, rfl, authOmega _ _, authRho _ _, ⟨⟨4, _, rfl, rfl, rfl⟩, ?_, ?_⟩,
      trivial, trivial, fun h => h, fun _ => ⟨rfl, authOmega _ _⟩, (fun n h => by cases h),
      (fun _ _ _ => rfl), ⟨1, ⟨dρ1, rfl, rfl⟩, Or.inl rfl⟩, 0, ⟨dω, rfl, rfl⟩,
      fun _ => ⟨⟨0, .neg⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩⟩
    · apply notOutcome_of
      rw [J_k5]
      simp [rp1, rp2, rp3, rp4, rp5, Kind.resolves, rq1, rq4]
    · apply notAttributed_of
      rw [J_k5]
      simp [rp1, rp2, rp3, rp4, rp5, g2, g5]
    · apply notRevoked_of
      rw [J_k5]
      simp [rp1, rp2, rp3, rp4, rp5]
  · refine ⟨⟨.omega, .rho, opA⟩, .client, 0, false, none, .member, 0, 1, 3, 2, .pos, [], W6,
      [], [], [], ⟨3, _, rfl, rfl, rfl⟩, rfl, ⟨4, _, rfl, rfl, rfl⟩, ⟨dω, rfl, rfl⟩,
      ⟨dρ1, rfl, rfl⟩, .nil, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩,
      Or.inr ⟨⟨0, .neg⟩, by decide, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, rfl⟩, rfl⟩
  · refine ⟨⟨_, rfl, trivial⟩, ⟨enc dρ1, rfl, by decide, by decide⟩, ⟨_, rfl, trivial⟩,
      ⟨by decide, ?_⟩, trivial⟩
    data_eq
  · exact ⟨rfl, rfl, ⟨.omega, .rho, opA⟩, ⟨3, _, rfl, rfl, rfl⟩, rfl⟩

/-! ## Commit 7: A requests a binding to name 0 -/

def rp7 : Res := ⟨creA, [], 0, [], .ord (some ⟨some ⟨2, .neg⟩, opBind⟩)⟩
def W7 : IO Nat Data := [(⟨2, .neg⟩, msg 1 0 7)]
def w7 : List Step := [.comp 3 (enc dA + outSum W7)] ++ writesFrom (enc dA) W7
def γ7 : Gam := ⟨[creA], [], some ⟨creA, .rho, opBind⟩⟩
def k7 : KSt := next k6 rp7 w7 γ7

theorem J_k7 : k7.J = [⟨0, rp1, w1, γ1⟩, ⟨0, rp2, w2, γ2⟩, ⟨0, rp3, w3, γ3⟩, ⟨0, rp4, w4, γ4⟩,
    ⟨0, rp5, w5, γ5⟩, ⟨0, rp6, w6, γ6⟩, ⟨0, rp7, w7, γ7⟩] := rfl

/-- No record of the run is a revocation. -/
theorem noRevoke_k6 : ∀ rec ∈ k6.J, ∀ g, rec.r.kind ≠ .revoke g := by
  rw [J_k6]; simp [rp1, rp2, rp3, rp4, rp5, rp6]

/-- A holds the client grant `g5`, attributed to it at its creation. -/
theorem authA {k : KSt} (hJ : ∃ rest, k.J = k6.J ++ rest)
    (hrest : ∀ rec ∈ k.J, ∀ g, rec.r.kind ≠ .revoke g) (x : Action SpecId Nat)
    (hx : permits .member x) : Authorized K k.J creA x := by
  obtain ⟨rest, hk⟩ := hJ
  refine ⟨.issued g5, .member, Or.inr (Or.inr ⟨g5, rq4, .client, rfl,
    ⟨4, ⟨0, rp5, w5, γ5⟩, ?_, rfl, rfl⟩, ⟨5, ⟨0, rp6, w6, γ6⟩, rq4, 0, ?_, rfl, rfl⟩⟩),
    notRevoked_of hrest g5, hx⟩
  · rw [hk, List.getElem?_append_left (by rw [J_k6]; decide)]; rfl
  · rw [hk, List.getElem?_append_left (by rw [J_k6]; decide)]; rfl

theorem commit7 : CommitOf K k6 rp7 k7 := by
  apply commitOf_next (a := 3) (d := dA)
  · refine ⟨rfl, rfl, List.nodup_nil, by simp [inst, rp7], by simp [inst, rp7], trivial, trivial,
      fun h => absurd h (by decide)⟩
  · refine ⟨authA ⟨[], by simp⟩ noRevoke_k6 _ trivial, ?_⟩
    intro decl h p hp
    cases h; cases hp
    exact ⟨by decide, rfl⟩
  · exact ⟨W7, ⟨[], .nil, rfl⟩, rfl⟩
  · refine ⟨⟨_, rfl, trivial⟩, ⟨by decide, ?_⟩, trivial⟩
    data_eq
  · exact ⟨rfl, ⟨.rho, rfl, Or.inr ⟨_, 1, rfl, ⟨by decide, rfl⟩, ⟨dρ1, rfl, rfl⟩⟩⟩, rfl⟩

/-! ## Commit 8: ρ binds A to B over a new channel `f = 3` -/

def rp8 : Res := ⟨.rho, [], dρ1.b, [], .bind rq7⟩
def W8 : IO Nat Data := [(⟨2, .pos⟩, msg 4 0 8), (⟨1, .pos⟩, msg 4 0 8)]
def w8 : List Step :=
  [.comp 1 (enc dρ1 + outSum W8), .dup 1 2 ⟨1, .pos⟩ 3 .pos, .xfer ⟨3, .pos⟩ ⟨2, .pos⟩ 3] ++
    writesFrom (enc dρ1) W8
def γ8 : Gam := ⟨[.rho, creA, creB], [(.bind, 3)], none⟩
def k8 : KSt := next k7 rp8 w8 γ8

theorem J_k8 : k8.J = [⟨0, rp1, w1, γ1⟩, ⟨0, rp2, w2, γ2⟩, ⟨0, rp3, w3, γ3⟩, ⟨0, rp4, w4, γ4⟩,
    ⟨0, rp5, w5, γ5⟩, ⟨0, rp6, w6, γ6⟩, ⟨0, rp7, w7, γ7⟩, ⟨0, rp8, w8, γ8⟩] := rfl

theorem commit8 : CommitOf K k7 rp8 k8 := by
  apply commitOf_next (a := 1) (d := dρ1)
  · refine ⟨rfl, rfl, List.nodup_nil, by simp [inst, rp8], by simp [inst, rp8], trivial, trivial,
      fun _ _ _ => rfl⟩
  · refine ⟨rfl, Or.inr rfl, ?_, ⟨creA, .rho, opBind⟩, 0, reg3, creB, 3, 2, dB,
      ⟨6, _, rfl, rfl, rfl⟩, rfl, rfl, rfl, by decide, by decide, by decide, by decide,
      ⟨dA, rfl, rfl⟩, rfl, rfl, by decide,
      authA ⟨[⟨0, rp7, w7, γ7⟩], rfl⟩ (by rw [J_k7]; simp [rp1, rp2, rp3, rp4, rp5, rp6, rp7]) _
        trivial, trivial⟩
    apply notOutcome_of
    rw [J_k7]
    simp [rp1, rp2, rp3, rp4, rp5, rp6, rp7, Kind.resolves, rq1, rq4, rq7]
  · refine ⟨⟨creA, .rho, opBind⟩, 0, reg3, creB, 3, 2, 2, 1, .pos, .pos, 3, .pos, [], W8,
      ⟨6, _, rfl, rfl, rfl⟩, rfl, rfl, ⟨dA, rfl, rfl⟩, ⟨dB, rfl, rfl⟩, ?_, ?_,
      ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, rfl, .nil, rfl⟩
    · refine ⟨⟨0, 6, .control⟩, rfl, ⟨5, _, rfl, rfl, by simp [γ6], ?_⟩, by decide⟩
      apply later_of_drop
      rw [J_k7]
      simp [w7, W7, writesFrom]
    · refine ⟨⟨0, 3, .control⟩, rfl, ⟨2, _, rfl, rfl, by simp [γ3], ?_⟩, by decide⟩
      apply later_of_drop
      rw [J_k7]
      simp [w4, w5, w6, w7, W4, W6, W7, writesFrom]
  · refine ⟨⟨_, rfl, trivial⟩, ⟨by decide, ⟨rfl, rfl, by decide⟩, by decide⟩,
      ⟨by decide, by decide, ⟨rfl, rfl, by decide⟩⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, trivial⟩
    · data_eq [W8]
    · data_eq [W8]
  · exact ⟨rfl, rfl, ⟨creA, .rho, opBind⟩, 0, reg3, creB, ⟨6, _, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- B holds the server grant `g2`, attributed to it at its creation. -/
theorem authB {k : KSt} (hJ : ∃ rest, k.J = k3.J ++ rest)
    (hrest : ∀ rec ∈ k.J, ∀ g, rec.r.kind ≠ .revoke g) (x : Action SpecId Nat)
    (hx : permits .member x) : Authorized K k.J creB x := by
  obtain ⟨rest, hk⟩ := hJ
  refine ⟨.issued g2, .member, Or.inr (Or.inr ⟨g2, rq1, .server, rfl,
    ⟨1, ⟨0, rp2, w2, γ2⟩, ?_, rfl, rfl⟩, ⟨2, ⟨0, rp3, w3, γ3⟩, rq1, 0, ?_, rfl, rfl⟩⟩),
    notRevoked_of hrest g2, hx⟩
  · rw [hk, List.getElem?_append_left (by rw [J_k3]; decide)]; rfl
  · rw [hk, List.getElem?_append_left (by rw [J_k3]; decide)]; rfl

/-! ## Commit 9: A writes the data to B over `f` -/

def rp9 : Res := ⟨creA, [], 0, [(⟨3, .pos⟩, payload)], .ord none⟩
def W9 : IO Nat Data := [(⟨3, .pos⟩, payload)]
def w9 : List Step := [.comp 3 (enc dA + outSum W9)] ++ writesFrom (enc dA) W9
def γ9 : Gam := ⟨[creA], [], none⟩
def k9 : KSt := next k8 rp9 w9 γ9

theorem J_k9 : k9.J = k8.J ++ [⟨0, rp9, w9, γ9⟩] := rfl

theorem noRevoke_k9 : ∀ rec ∈ k9.J, ∀ g, rec.r.kind ≠ .revoke g := by
  rw [J_k9, J_k8]; simp [rp1, rp2, rp3, rp4, rp5, rp6, rp7, rp8, rp9]

theorem commit9 : CommitOf K k8 rp9 k9 := by
  apply commitOf_next (a := 3) (d := dA)
  · refine ⟨rfl, rfl, List.nodup_nil, by simp [inst, rp9], ?_, trivial, trivial,
      fun h => absurd h (by decide)⟩
    intro x hx
    simp only [inst, rp9, List.map_cons, List.map_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨by decide, rfl⟩
  · exact ⟨authA ⟨[⟨0, rp7, w7, γ7⟩, ⟨0, rp8, w8, γ8⟩], rfl⟩
      (fun rec h => noRevoke_k9 rec (List.mem_append_left _ h)) _ trivial,
      fun decl h => by cases h⟩
  · exact ⟨W9, ⟨[], .nil, rfl⟩, rfl⟩
  · refine ⟨⟨_, rfl, trivial⟩, ⟨by decide, ?_⟩, trivial⟩
    data_eq [W9]
  · exact ⟨rfl, rfl, rfl⟩

/-! ## Commit 10: B reads the data into its state -/

def rp10 : Res := ⟨creB, [(⟨3, .neg⟩, payload)], payload, [], .ord none⟩
def w10 : List Step := [.read ⟨3, .pos⟩ 0 payload, .comp 2 (enc dB1 + outSum ([] : IO Nat Data))]
def γ10 : Gam := ⟨[creB], [], none⟩
def k10 : KSt := next k9 rp10 w10 γ10

theorem J_k10 : k10.J = k9.J ++ [⟨0, rp10, w10, γ10⟩] := rfl

theorem noRevoke_k10 : ∀ rec ∈ k10.J, ∀ g, rec.r.kind ≠ .revoke g := by
  intro rec h
  rw [J_k10, List.mem_append, List.mem_singleton] at h
  rcases h with h | rfl
  · exact noRevoke_k9 rec h
  · simp [rp10]

theorem commit10 : CommitOf K k9 rp10 k10 := by
  apply commitOf_next (a := 2) (d := dB)
  · refine ⟨rfl, rfl, by simp [inst, rp10], ?_, by simp [inst, rp10], trivial, trivial,
      fun h => absurd h (by decide)⟩
    intro x hx
    simp only [inst, rp10, List.mem_singleton] at hx
    subst hx
    exact ⟨⟨by decide, rfl⟩, ⟨by decide, 0, by data_eq⟩⟩
  · exact ⟨authB ⟨[⟨0, rp4, w4, γ4⟩, ⟨0, rp5, w5, γ5⟩, ⟨0, rp6, w6, γ6⟩, ⟨0, rp7, w7, γ7⟩,
      ⟨0, rp8, w8, γ8⟩, ⟨0, rp9, w9, γ9⟩], rfl⟩ noRevoke_k9 _ trivial, fun decl h => by cases h⟩
  · exact ⟨[], ⟨[.read ⟨3, .pos⟩ 0 payload], .cons ⟨0, rfl⟩ .nil, rfl⟩, rfl⟩
  · refine ⟨⟨by decide, by data_eq, _, rfl⟩, ⟨_, rfl, trivial⟩, trivial⟩
  · exact ⟨rfl, rfl, rfl⟩

/-! ## Commit 11: B hands its end of `f` to A -/

def rp11 : Res := ⟨creB, [], payload, [], .move (.xfer ⟨3, .neg⟩ ⟨3, .neg⟩)⟩
def w11 : List Step :=
  [.comp 2 (enc dB1 + outSum ([] : IO Nat Data)), .xfer ⟨3, .neg⟩ ⟨3, .neg⟩ 3]
def γ11 : Gam := ⟨[creB], [], none⟩
def k11 : KSt := next k10 rp11 w11 γ11

theorem J_k11 : k11.J = k10.J ++ [⟨0, rp11, w11, γ11⟩] := rfl

theorem noRevoke_k11 : ∀ rec ∈ k11.J, ∀ g, rec.r.kind ≠ .revoke g := by
  intro rec h
  rw [J_k11, List.mem_append, List.mem_singleton] at h
  rcases h with h | rfl
  · exact noRevoke_k10 rec h
  · simp [rp11]

/-- `f = 3` is never a control link. -/
theorem noCtl3_k11 : ∀ rec ∈ k11.J, (Tag.control, 3) ∉ rec.γ.chans := by
  rw [J_k11, J_k10, J_k9, J_k8]
  simp [γ1, γ2, γ3, γ4, γ5, γ6, γ7, γ8, γ9, γ10, γ11]

theorem commit11 : CommitOf K k10 rp11 k11 := by
  apply commitOf_next (a := 2) (d := dB1)
  · refine ⟨rfl, rfl, List.nodup_nil, by simp [inst, rp11], by simp [inst, rp11], trivial,
      trivial, fun h => absurd h (by decide)⟩
  · refine ⟨authB ⟨[⟨0, rp4, w4, γ4⟩, ⟨0, rp5, w5, γ5⟩, ⟨0, rp6, w6, γ6⟩, ⟨0, rp7, w7, γ7⟩,
      ⟨0, rp8, w8, γ8⟩, ⟨0, rp9, w9, γ9⟩, ⟨0, rp10, w10, γ10⟩], rfl⟩ noRevoke_k10 _ trivial,
      notProtected_of (by decide) (fun rec h => noCtl3_k11 rec (List.mem_append_left _ h)),
      ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, 3, dA, by decide, ⟨by decide, rfl⟩, rfl, trivial⟩
  · exact ⟨[], _, .nil, ⟨3, ⟨by decide, rfl⟩, rfl⟩, rfl⟩
  · exact ⟨⟨_, rfl, trivial⟩, ⟨by decide, by decide, rfl, rfl, by decide⟩, trivial⟩
  · exact ⟨rfl, rfl, rfl⟩

/-! ## Commit 12: A closes `f` -/

def rp12 : Res := ⟨creA, [(⟨3, .neg⟩, 0), (⟨3, .pos⟩, 0)], 0, [], .close 3⟩
def w12 : List Step :=
  [.read ⟨3, .pos⟩ 0 0, .read ⟨3, .neg⟩ 0 0, .comp 3 (enc dA + outSum ([] : IO Nat Data)), .redc 3]
def γ12 : Gam := ⟨[creA], [], none⟩
def k12 : KSt := next k11 rp12 w12 γ12

theorem J_k12 : k12.J = k11.J ++ [⟨0, rp12, w12, γ12⟩] := rfl

theorem commit12 : CommitOf K k11 rp12 k12 := by
  apply commitOf_next (a := 3) (d := dA)
  · refine ⟨rfl, rfl, by simp [inst, rp12], ?_, by simp [inst, rp12], trivial, trivial,
      fun h => absurd h (by decide)⟩
    intro x hx
    simp only [inst, rp12, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨⟨by decide, rfl⟩, ⟨by decide, 0, by data_eq⟩⟩
    · exact ⟨⟨by decide, rfl⟩, ⟨by decide, 0, by data_eq⟩⟩
  · refine ⟨authA ⟨[⟨0, rp7, w7, γ7⟩, ⟨0, rp8, w8, γ8⟩, ⟨0, rp9, w9, γ9⟩, ⟨0, rp10, w10, γ10⟩,
      ⟨0, rp11, w11, γ11⟩], rfl⟩ noRevoke_k11 _ trivial, notProtected_of (by decide) noCtl3_k11,
      ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨0, 0, rfl, ⟨by decide, by data_eq⟩,
      ⟨by decide, by data_eq⟩⟩, by simp [inst, rp12]⟩
  · exact ⟨0, 0, rfl, rfl⟩
  · exact ⟨⟨by decide, by data_eq, _, rfl⟩, ⟨by decide, by data_eq, _, rfl⟩, ⟨_, rfl, trivial⟩,
      ⟨by decide, rfl, by data_eq, by data_eq⟩, trivial⟩
  · exact ⟨rfl, rfl, rfl⟩

/-! ## Commit 13: B terminates -/

def rp13 : Res := ⟨creB, [], payload, [], .term⟩
/-- The binding message Root wrote to B's control link in commit 8, still unread. -/
def bound8 : Data := msg 4 0 8
def w13 : List Step :=
  [.xfer ⟨1, .neg⟩ ⟨1, .neg⟩ 1, .read ⟨1, .pos⟩ 0 bound8, .read ⟨1, .neg⟩ 0 0,
   .comp 1 (enc { dρ1 with b := 0 }), .redc 1, .rede 2]
def γ13 : Gam := ⟨[creB, .rho], [], none⟩
def k13 : KSt := next k12 rp13 w13 γ13

theorem J_k13 : k13.J = k12.J ++ [⟨0, rp13, w13, γ13⟩] := rfl

theorem mem_L_k12 (c : Nat) : c ∈ k12.M.1.L ↔ c = 0 ∨ c = 1 ∨ c = 2 := by
  have h : k12.M.1.L = (((M0.1.L.insert 1).insert 2).insert 3).erase 3 := by
    simp only [k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0, next, KernelModel.init,
      L_applyPath, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, W1, W3, W4, W6, W7, W8, W9,
      writesFrom, List.cons_append, List.nil_append, List.foldl, Lstep]
    rfl
  rw [h]
  simp only [FinSet.mem_erase, FinSet.mem_insert, mem_L0]
  constructor
  · rintro ⟨h3, h | h | h | h⟩
    · exact absurd h h3
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · rintro (h | h | h) <;> subst h <;> decide

/-- Root's absorbed state: the registry loses B's name and nothing else. -/
theorem absorbs13 : Absorbs K creB dρ1 1 bound8 0 0 := by
  refine ⟨trivial, trivial, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn; rfl
  · show registry 0 n = dropCre (registry (regOne 0 _ _) n) creB
    rw [regOne_other _ _ hn]
    simp [registry, dropCre]

theorem ctlB_k12 : CtlChan k12 creB 1 := by
  refine ⟨⟨0, 3, .control⟩, rfl, ⟨2, _, rfl, rfl, by simp [γ3], ?_⟩, (mem_L_k12 1).mpr (by simp)⟩
  apply later_of_drop
  rw [J_k12, J_k11, J_k10, J_k9, J_k8]
  simp [w4, w5, w6, w7, w8, w9, w10, w11, w12, W4, W6, W7, W8, W9, writesFrom]

theorem payload_ctl_pos : Payload k12.M ⟨1, .pos⟩ bound8 := by
  refine ⟨by decide, ?_⟩
  show (0 : Data) + bound8 = bound8
  data_eq

theorem commit13 : CommitOf K k12 rp13 k13 := by
  apply commitOf_next (a := 2) (d := dB1)
  · refine ⟨rfl, rfl, List.nodup_nil, by simp [inst, rp13], by simp [inst, rp13], trivial,
      trivial, fun h => absurd h (by decide)⟩
  · refine ⟨by decide, by decide,
      authB ⟨[⟨0, rp4, w4, γ4⟩, ⟨0, rp5, w5, γ5⟩, ⟨0, rp6, w6, γ6⟩, ⟨0, rp7, w7, γ7⟩,
        ⟨0, rp8, w8, γ8⟩, ⟨0, rp9, w9, γ9⟩, ⟨0, rp10, w10, γ10⟩, ⟨0, rp11, w11, γ11⟩,
        ⟨0, rp12, w12, γ12⟩], rfl⟩ ?_ _ trivial,
      rfl, rfl, 1, .neg, 1, dρ1, bound8, 0, 0, ctlB_k12, ?_, rfl, rfl, ⟨by decide, rfl⟩,
      payload_ctl_pos, ⟨by decide, rfl⟩, absorbs13⟩
    · intro rec h
      rw [J_k12, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact noRevoke_k11 rec h
      · simp [rp12]
    · -- B's only endpoint is its end of the control link
      rintro ⟨c, σ⟩
      rw [SharedState.mem_ownedRefs_iff]
      constructor
      · rintro ⟨hp, ho⟩
        rcases (mem_L_k12 c).mp hp with rfl | rfl | rfl <;> cases σ <;>
          first | rfl | exact absurd ho (by decide +revert)
      · intro h
        cases h
        exact ⟨(mem_L_k12 1).mpr (by simp), rfl⟩
  · exact ⟨1, dρ1, 0, 1, .neg, bound8, 0, rfl, rfl, ctlB_k12, ⟨by decide, rfl⟩,
      payload_ctl_pos, ⟨by decide, rfl⟩, absorbs13, rfl⟩
  · refine ⟨⟨by decide, by decide, rfl, rfl, by decide⟩, ⟨by decide, rfl, _, rfl⟩,
      ⟨by decide, by data_eq, _, rfl⟩, ⟨_, rfl, trivial⟩, ⟨by decide, rfl, rfl, rfl⟩,
      ⟨by decide, ?_⟩, trivial⟩
    -- after the reductions B owns nothing
    apply FinSet.ext
    rintro ⟨c, σ⟩
    simp only [SharedState.mem_ownedRefs_iff, FinSet.not_mem_empty, iff_false]
    rintro ⟨hp, ho⟩
    have hp' := hp
    simp only [L_apply, Lstep, FinSet.mem_erase] at hp'
    rcases hp' with ⟨hc, hm⟩
    rcases (mem_L_k12 c).mp hm with rfl | rfl | rfl
    · cases σ <;> exact absurd ho (by decide +revert)
    · exact hc rfl
    · cases σ <;> exact absurd ho (by decide +revert)
  · exact ⟨rfl, rfl, rfl⟩

/-! ## Restore and recovery -/

/-- Restore to the journal prefix of length 12, before B's termination. -/
def kR : KSt := ⟨replay K (k13.J.take 12), k13.J.take 12, 1⟩

theorem restore13 : Restore K k13 kR :=
  Restore.mk (i := 12) (by rw [J_k13, List.length_append, J_k12, J_k11, J_k10, J_k9, J_k8]; decide)
    trivial

theorem replay_next {k : KSt} {rp : Res} {w : List Step} {γ : Gam}
    (h : replay K k.J = k.M) : replay K (next k rp w γ).J = (next k rp w γ).M := by
  simp only [replay, next_J, List.foldl_append, List.foldl_cons, List.foldl_nil] at h ⊢
  rw [h]; rfl

theorem replay_k12 : replay K k12.J = k12.M :=
  replay_next <| replay_next <| replay_next <| replay_next <| replay_next <| replay_next <|
  replay_next <| replay_next <| replay_next <| replay_next <| replay_next <| replay_next <|
  (rfl : replay K k0.J = k0.M)

theorem take_k13 : k13.J.take 12 = k12.J := by
  rw [J_k13]
  exact List.take_left' (by rw [J_k12, J_k11, J_k10, J_k9, J_k8]; rfl)

/-- The restore brings back the state committed before the termination: B with the data it
    received, its control link, and Root's registry entry for name 0. In the terminated state
    B is gone and the registry is empty. -/
theorem restore_recovers :
    kR.M = k12.M ∧ kR.J = k12.J ∧
    EnvAt K kR.M 2 dB1 ∧ dB1.b = payload ∧ Owns kR.M 2 ⟨1, .neg⟩ ∧ Owns kR.M 1 ⟨1, .pos⟩ ∧
    EnvAt K kR.M 1 dρ1 ∧ K.registry dρ1.b 0 = some (creB, reg3) ∧
    k13.M.2.lookup 2 = none ∧ EnvAt K k13.M 1 { dρ1 with b := 0 } ∧
    ∀ n, K.registry (0 : Data) n = none := by
  have hM : kR.M = k12.M := by
    show replay K (k13.J.take 12) = k12.M
    rw [take_k13, replay_k12]
  refine ⟨hM, take_k13, ?_, rfl, ?_, ?_, ?_, rfl, rfl, rfl, fun n => by simp [K, registry]⟩ <;>
    rw [hM]
  · rfl
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩
  · rfl

/-! ## K-B5 -/

/-- K-B5 for the concrete model: one run from `k₀` with a provision, a binding, ordinary
    execution, a close, a termination and a restore. -/
theorem k_B5 : K_B5 K := by
  refine ⟨[k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, kR], rfl,
    ⟨Or.inl ⟨_, commit1⟩, Or.inl ⟨_, commit2⟩, Or.inl ⟨_, commit3⟩, Or.inl ⟨_, commit4⟩,
     Or.inl ⟨_, commit5⟩, Or.inl ⟨_, commit6⟩, Or.inl ⟨_, commit7⟩, Or.inl ⟨_, commit8⟩,
     Or.inl ⟨_, commit9⟩, Or.inl ⟨_, commit10⟩, Or.inl ⟨_, commit11⟩, Or.inl ⟨_, commit12⟩,
     Or.inl ⟨_, commit13⟩, Or.inr restore13, trivial⟩,
    ⟨2, _, _, ⟨k2, k3, rfl, rfl, ⟨_, commit3⟩, rfl, rfl⟩, trivial⟩,
    ⟨7, _, _, ⟨k7, k8, rfl, rfl, ⟨_, commit8⟩, rfl, rfl⟩, trivial⟩,
    ⟨0, _, _, ⟨k0, k1, rfl, rfl, ⟨_, commit1⟩, rfl, rfl⟩, trivial⟩,
    ⟨11, _, _, ⟨k11, k12, rfl, rfl, ⟨_, commit12⟩, rfl, rfl⟩, trivial⟩,
    ⟨12, _, _, ⟨k12, k13, rfl, rfl, ⟨_, commit13⟩, rfl, rfl⟩, trivial⟩,
    ⟨13, k13, kR, rfl, rfl, restore13⟩⟩

end Entelia.Kernel.Model
