/-
  Entelia-Core — Contracts: theorem statements (`spec/core.md` C8.4)

  The statements Core proves, as propositions, each for every program satisfying the named
  contract (T3) under its stated composition conditions. None changes the execution
  semantics: every hypothesis is on the run, on a conforming executor's history, or a
  composition condition. A statement whose hypothesis fails is inapplicable; the run stays
  legal.

  Proved here, because they are projections of the contracts or combinations of their
  hypotheses: R-4 (`r4`) and persistent access (`x4_persistent`). The others are open
  (C12.3 steps 2–4): X-1 (`X1Stmt`, `X1OwnStmt`), R-1, R-5/R-5′, V-1/V-2 (with SEM typed
  initialization), V-2′, X4.1, X4.3, C6.4 steps 2–5 (`CompositionStmt`) and steps 1–5
  (`SystemStmt`). X-1 is split: `X1Stmt` is the association X1 gives for any effects, and
  `X1OwnStmt` adds ownership of the reported endpoints from a property of the role's effects
  (`Effects.Transfers`). Inherited and not restated: T2 (`d_T_commit`, `c_T_commit`), K7 for
  Stop (`term_refused`, `D_I`), local naming R-3 (names are distinct because `ent` is a
  partial map), refusal (an answer `refused` has no effect steps assigned, by `X1Asg`).
-/

import Entelia.Core.Contract.Registry

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized

set_option linter.unusedSectionVars false

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X]
  [DecidableEq Msg]

local notation "E" => CName E0 X
local notation "C" => Msgs Msg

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

/-- The common hypotheses of X-1: their channel is allocated by the transition at `j1` (not
    live before it); `A` holds `c` and the conforming responder `R` holds `c̄` from then until
    `A`'s commit at `jv` (H1, H-resp), canonical names; that commit reads through `c` a payload with an occurrence of
    `μ`, `ans(μ) = (m, ok N)`. -/
def X1Hyp (ℓ : C → C → Prop) (M0 : RawState4 U E C) (π : Protocol E Msg) (Acc : Policy E Msg)
    (RO : Effects E Msg) (tr : List (TrStep W X U E C)) (creA creR : Cre U) (c : Ref E)
    (j1 jv : Nat) (m : Msg) (Ns : List (Ref E)) : Prop :=
  RunHyp ℓ M0 tr ∧ CanonAll tr ∧ ConformsOn (X1 π Acc RO) creR tr ∧
    c.chan ∉ (stateAt M0 tr j1).k.M.1.L ∧
    HoldsOn M0 tr creA c (j1 + 1) jv ∧ HoldsOn M0 tr creR c.dual (j1 + 1) jv ∧
    ∃ Λ lw u v μ, CommitAt tr jv creA Λ lw ∧ LStep.read c u v ∈ lw ∧ 0 < Msgs.count μ v ∧
      π.ans μ = some (m, .ok Ns)

/-- C3.4, Theorem X-1, the association, for any effects `RO`. Under `X1Hyp`, `R`'s retained
    history has a read occurrence of `m` through `c̄`, accepted at its view; a commit `cE` of
    `R` between that read and `jv` has effect steps `S` with `ResultOf(m, c, N, S)`.
    Provenance is by the writing occurrence (G5), with the writer's ownership at that write:
    some executor `W` has a write occurrence of `m` through `c` in its retained history, no
    later than the read and not before the allocation; if it is after the allocation commit,
    `W` is `A`, who holds `c` from then on. In the allocation commit itself the allocator may
    write `m` and then give `c` to `A`, so `W` need not be `A` there. The bounds are `≤`: the
    allocation commit may also write the request (and, for a self-channel, read and answer
    it). X1 alone says nothing about who owns `N`: that depends on what `RO` is
    (`X1OwnStmt`). -/
def X1Stmt (ℓ : C → C → Prop) (M0 : RawState4 U E C) (π : Protocol E Msg) (Acc : Policy E Msg)
    (RO : Effects E Msg) : Prop :=
  ∀ (tr : List (TrStep W X U E C)) creA creR (c : Ref E) j1 jv m Ns,
    X1Hyp ℓ M0 π Acc RO tr creA creR c j1 jv m Ns →
    let hR := hist creR (tr.take (jv + 1))
    ∃ (mo : MOcc Msg), ∃ cR cE, ∃ (S : List Nat), ∃ Λo,
      ReadOcc hR mo c.dual ∧ mo.msg = m ∧ hR[mo.o.1]? = some cR ∧ j1 ≤ cR.idx ∧
      viewAt hR mo.o = some Λo ∧ Acc Λo c.dual m ∧
      (∃ creW, ∃ (oW : MOcc Msg), ∃ cW,
        let hW := hist creW (tr.take (jv + 1))
        WriteOcc hW oW c ∧ oW.msg = m ∧ hW[oW.o.1]? = some cW ∧ j1 ≤ cW.idx ∧
        cW.idx ≤ cR.idx ∧ (j1 < cW.idx → creW = creA)) ∧
      cE ∈ hR ∧ cR.idx ≤ cE.idx ∧ cE.idx ≤ jv ∧ RO m c.dual Ns cE.view cE.steps S

/-- No step of `lw` after index `j` moves an endpoint of `rs`, whether or not it is an effect
    step. -/
def NoMoveAfter (lw : List (LStep E C)) (j : Nat) (rs : List (Ref E)) : Prop :=
  ∀ (j' : Nat), ∀ t, j < j' → lw[j']? = some t → ∀ r ∈ rs, ¬ Moves r t

/-- C3.4, Theorem X-1, capability handover, for effects that transfer every reported endpoint
    over `c̄` (`Effects.Transfers`, a property of R's lookup and P's handover). Two facts, kept
    apart:
    * at the transfer: the effect commit `cE` has, for each `g ∈ N`, a step `xfer g c̄` at
      some `j`, which moves `g` to the owner of `c` at that step (Rule 5.6). That owner is a
      fact of the step, not of the commit boundary: the channel may be allocated in `cE`, and
      `c` may change hands inside it. Only `R` acts during `cE`, so if no later step of `cE`
      moves `c` or `g`, the owner of `c` at the step is its owner right after `cE`, and so is
      the owner of `g` (in `S` or not; in a self-request `R` may still hold both);
    * the requester: with `A` holding `c` right after `cE` (from H1 when `cE.idx < jv`), `A`
      owns `g` right after `cE`. -/
def X1OwnStmt (ℓ : C → C → Prop) (M0 : RawState4 U E C) (π : Protocol E Msg) (Acc : Policy E Msg)
    (RO : Effects E Msg) : Prop :=
  RO.Transfers →
  ∀ (tr : List (TrStep W X U E C)) creA creR (c : Ref E) j1 jv m Ns,
    X1Hyp ℓ M0 π Acc RO tr creA creR c j1 jv m Ns →
    let hR := hist creR (tr.take (jv + 1))
    ∃ cE, ∃ (S : List Nat), cE ∈ hR ∧ j1 ≤ cE.idx ∧ cE.idx ≤ jv ∧
      RO m c.dual Ns cE.view cE.steps S ∧
      ∀ g ∈ Ns, ∃ j ∈ S, cE.steps[j]? = some (LStep.xfer g c.dual) ∧
        (NoMoveAfter cE.steps j [g, c] →
          (∀ cre, OwnerIs M0 (stateAt M0 tr (cE.idx + 1)) cre c →
            OwnerIs M0 (stateAt M0 tr (cE.idx + 1)) cre g) ∧
          (cE.idx < jv → OwnerIs M0 (stateAt M0 tr (cE.idx + 1)) creA g))

/-! ## Registry (C5.2) -/

/-- C5.2, R-1 over the whole lifecycle, for a registry created at run time or in `M0`. With
    canonical names for its commits and consistency in each, if the data it has before any
    retained commit (its initial data) designates only endpoints it owns (the hypothesis on
    the creating commit), then in every state every designated endpoint (entries and `Res`)
    is the registry's. -/
def R1Stmt {N K : Type} (ℓ : C → C → Prop) (M0 : RawState4 U E C) (R : RRole N K E Msg) :
    Prop :=
  ∀ (tr : List (TrStep W X U E C)) creR, RunHyp ℓ M0 tr → CanonOf creR tr →
    ConformsOn (fun h => ∀ c ∈ h, R.Consist ℓ c.view c.steps) creR tr →
    (∀ j ≤ tr.length, (hist creR (tr.take j) : List (LCommit E C)) = [] →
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
theorem r4 {N K : Type} {π : Protocol E Msg} {ρE : EnvRep E C} {ℓ : C → C → Prop}
    {R : RRole N K E Msg} {h : List (LCommit E C)} (hc : R.Contract π ρE ℓ h) :
    ∀ k c n p, h[k]? = some c → R.Added c n p →
      ∃ (mo : MOcc Msg), ∃ cb Λ, ReadOcc h mo cb ∧ mo.o.1 ≤ k ∧ viewAt h mo.o = some Λ ∧
        R.Allow Λ cb mo.msg ∧
        ((∃ κ, R.req mo.msg = some (.create n κ)) ∨ R.req mo.msg = some (.register n p)) := by
  obtain ⟨_, ⟨a⟩, _, _⟩ := hc
  intro k c n p hk hadd
  obtain ⟨cb, hr, hle, ⟨Λ, hv, hal⟩, hkind⟩ := a.ok k c n p hk hadd
  refine ⟨a.rd k n, cb, Λ, hr, hle, hv, hal, ?_⟩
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
def R5Stmt {N K : Type} (ℓ : C → C → Prop) (M0 : RawState4 U E C) (R : RRole N K E Msg) :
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
    `b` (the owner of `q̄`) is new, has data `v`, and owns exactly `q̄`, its access ends and
    `h`. Two facts about `v` are kept apart: `Prov` allowed it (the policy, from contract P),
    and it is a typed initial state of the SEM instance `I` (`TypedInit`, S-2), which comes
    from the provider's commit conforming with a type of `T` whose children are typed (SEM
    clause 4, `ChildrenFor`), not from P. -/
def V12Stmt (I : Instance E C) (T : I.T → Prop) (M0 : RawState4 U E C) (env : EnvClause E C)
    (P : PRole E Msg) : Prop :=
  ∀ (tr : List (TrStep W X U E C)) creP j Λ lw m ρ Ns S i q v acc hand,
    RunHyp I.ℓ M0 tr → CanonOf creP tr → CommitAt tr j creP Λ lw →
    ProvEffWith env P m ρ Ns Λ lw S i q v acc hand →
    ChildrenFor I T → ConfCommitIn I T (stateAt M0 tr j) creP lw →
    (∃ Λi, lviewAfter Λ (lw.take i) = some Λi ∧ P.Prov Λi ρ m v (acc.map (·.k))) ∧
    TypedInit I v ∧
    ∃ b, ownerOf (stateAt M0 tr (j + 1)).k.M q.dual = some b ∧
      b ∉ (stateAt M0 tr j).k.M.2.dom ∧ (stateAt M0 tr (j + 1)).k.M.2.lookup b = some v ∧
      ∀ r, ownerOf (stateAt M0 tr (j + 1)).k.M r = some b ↔
        r = q.dual ∨ (∃ a ∈ acc, r = a.child) ∨ (∃ hd, hand = some hd ∧ r = hd.h)

/-- C4.2, V-2′. Under the no-later-move condition on `q`, `g` and the far access ends, the
    counterparts of the child's endpoints at the end of the creating commit are: of `q̄`, the
    provider; of `h`, the owner of `ρ̄` at the commit; of the access end for `k`, the owner of
    `k̄` at the commit. The condition also keeps `k̄` and `ρ̄` in place within the commit (they
    move only if the provider holds them). -/
def V2'Stmt (ℓ : C → C → Prop) (M0 : RawState4 U E C) (env : EnvClause E C) (P : PRole E Msg) :
    Prop :=
  ∀ (tr : List (TrStep W X U E C)) creP j Λ lw m ρ Ns S i q v acc hand,
    RunHyp ℓ M0 tr → CanonOf creP tr → CommitAt tr j creP Λ lw →
    ProvEffWith env P m ρ Ns Λ lw S i q v acc hand →
    NoMove lw S (provEnds q acc hand ++ acc.map (fun a => a.k.dual) ++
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
def X41Stmt (ℓ : C → C → Prop) (M0 : RawState4 U E C) (π : Protocol E Msg) : Prop :=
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

/-- The composition conditions of C6.4 after binding: `A` (holding `cb̄` at `j2`) requests `B`
    from `P`: at `j2` `P` provisions with `Pending(h)` and hands `g` to `A`; at `j4` `A`
    delivers `d` into `R` (inheritance through `r`, or framing with `R = A`); at `j5` `B`,
    still pending, becomes ready. H1: `A` keeps `g`; H2: no `env` occurrence on `g` from the
    allocation of the handover channel to acceptance other than `A`'s delivery: none in the
    provisioning commit (written by `P` before it transfers `g`), and none in `A`'s other
    commits up to `j5` in `A`'s history retained at `j5` (`A` holds `g` from `j2 + 1`, so no
    one else writes on it); H3: `B` conforms to the child's clause and keeps `h`; retention of `d`
    and `d̄`; `B` keeps its reference. -/
def CompHyp (M0 : RawState4 U E C) (π : Protocol E Msg) (ρE : EnvRep E C) (P : PRole E Msg)
    (tr : List (TrStep W X U E C)) (creA creP creB creR : Cre U) (j2 j4 j5 j : Nat)
    (cb : Ref E) (v : C) (hd : HandStep E) (d : Ref E) : Prop :=
  j2 < j4 ∧ j4 < j5 ∧ j5 < j ∧
  -- provisioning (V-1, V-2) with E3
  (∃ ΛP lwP m S i q acc, CommitAt tr j2 creP ΛP lwP ∧
    ProvEffWith (EnvProv ρE) P m (some cb) [hd.g] ΛP lwP S i q v acc (some hd) ∧
    ρE.ref v = some (.pending hd.h) ∧ NoEnvOn π hd.g lwP ∧
    NoMove lwP S (provEnds q acc (some hd) ++ [cb.dual]) ∧
    OwnerIs M0 (stateAt M0 tr (j2 + 1)) creB q.dual) ∧
  -- delivery (C6.1 E3) with H1 and H2
  HoldsOn M0 tr creA hd.g (j2 + 1) j ∧
  (∃ ΛA lwA r, CommitAt tr j4 creA ΛA lwA ∧ Delivery π hd.g r d lwA ∧
    DeliveryStays lwA hd.g r d ∧
    (match r with
     | some r0 => OwnerIs M0 (stateAt M0 tr j4) creR r0.dual
     | none => creR = creA)) ∧
  (∀ c ∈ hist creA (tr.take (j5 + 1)), c.idx ≠ j4 → j2 < c.idx → c.idx ≤ j5 →
    NoEnvOn π hd.g c.steps) ∧
  -- acceptance (H3)
  HoldsOn M0 tr creB hd.h (j2 + 1) j ∧ ConformsOn (ChildOK π ρE) creB tr ∧
  (∃ ΛB lwB, CommitAt tr j5 creB ΛB lwB ∧ ρE.ref ΛB.priv = some (.pending hd.h) ∧
    ∀ ΛB', lviewAfter ΛB lwB = some ΛB' → ∃ d', ρE.ref ΛB'.priv = some (.endpoint d')) ∧
  -- retention
  HoldsOn M0 tr creR d.dual (j4 + 1) j ∧ HoldsOn M0 tr creB d (j4 + 1) j ∧
  RefKept M0 ρE tr creB j5 j

/-- The conclusion of C6.4 at `j`: `B` was created with the data `v` that `Prov` allowed, `A`
    holds `g` with `ḡ = h` held by `B`, and `B` has persistent access to `R` through the
    endpoint `A` delivered. -/
def CompConcl (M0 : RawState4 U E C) (ρE : EnvRep E C) (tr : List (TrStep W X U E C))
    (creA creB creR : Cre U) (j2 j : Nat) (v : C) (hd : HandStep E) (d : Ref E) : Prop :=
  (∃ b, (ids M0 (stateAt M0 tr (j2 + 1)).k.J).exec b = some creB ∧
    (stateAt M0 tr (j2 + 1)).k.M.2.lookup b = some v) ∧
  OwnerIs M0 (stateAt M0 tr j) creA hd.g ∧ OwnerIs M0 (stateAt M0 tr j) creB hd.h ∧
  PersistentAccess M0 ρE (stateAt M0 tr j) creB creR d

/-- C6.4, steps 2–5 as one theorem (provisioning, handover, delivery, acceptance): with `A`
    holding `cb̄` at `j2`, the composition conditions give the conclusion. -/
def CompositionStmt (ℓ : C → C → Prop) (M0 : RawState4 U E C) (π : Protocol E Msg)
    (ρE : EnvRep E C) (P : PRole E Msg) : Prop :=
  ∀ (tr : List (TrStep W X U E C)) creA creP creB creR j2 j4 j5 j cb v hd d,
    RunHyp ℓ M0 tr → CanonAll tr → OwnerIs M0 (stateAt M0 tr j2) creA cb.dual →
    CompHyp M0 π ρE P tr creA creP creB creR j2 j4 j5 j cb v hd d →
    CompConcl M0 ρE tr creA creB creR j2 j v hd d

/-! ### Hypotheses of the system composition theorem

  Each is a hypothesis on one party's behaviour, stated without presupposing the ownership it
  is used for: retention says "once held, kept", and the registry and provider hypotheses
  quantify over their effect commits, which the theorem finds through X-1. -/

/-- Retention: whenever `cre` owns `p` at some state up to `j2`, it owns it from then to
    `j2`. It does not say that `cre` ever owns `p`. -/
def Keeps (M0 : RawState4 U E C) (tr : List (TrStep W X U E C)) (cre : Cre U) (p : Ref E)
    (j2 : Nat) : Prop :=
  ∀ j j', j ≤ j' → j' ≤ j2 → OwnerIs M0 (stateAt M0 tr j) cre p →
    OwnerIs M0 (stateAt M0 tr j') cre p

/-- Retention by whoever holds `p`: every executor that owns `p` at a state up to `j2` keeps
    it to `j2` (H3 for the handover end, whoever the child is). -/
def KeptByHolder (M0 : RawState4 U E C) (tr : List (TrStep W X U E C)) (p : Ref E) (j2 : Nat) :
    Prop :=
  ∀ cre, Keeps M0 tr cre p j2

/-- In state `j`, the committed data of registry `creReg` has the entry `(n, q)`. -/
def EntryAt {N K : Type} (M0 : RawState4 U E C) (Rg : RRole N K E Msg)
    (tr : List (TrStep W X U E C)) (creReg : Cre U) (j : Nat) (n : N) (q : Ref E) : Prop :=
  ∃ b d, (ids M0 (stateAt M0 tr j).k.J).exec b = some creReg ∧
    (stateAt M0 tr j).k.M.2.lookup b = some d ∧ Rg.ent d n = some q

/-- The no-later-move condition of R-5 for every lookup of the registry's history: no step
    outside the lookup's effect steps moves `q̄`, `cb̄`, `g` or `ḡ`. -/
def LookupClean {N K : Type} (Rg : RRole N K E Msg) (h : List (LCommit E C)) : Prop :=
  ∀ c ∈ h, ∀ m cb Ns S, Rg.LookupEff m cb Ns c.view c.steps S →
    ∀ (i j : Nat), ∀ q f σ, c.steps[i]? = some (LStep.dup q f σ) →
      c.steps[j]? = some (LStep.xfer ⟨f, σ⟩ cb) → i ∈ S → j ∈ S →
      NoMove c.steps S [q.dual, cb.dual, ⟨f, σ⟩, (⟨f, σ⟩ : Ref E).dual]

/-- The provider's choices for request `m` in every provisioning commit of its history that
    hands over: environment E3 (`Pending(h)`), no `env` occurrence on `g` (H2 in the
    provisioning commit), and the no-later-move condition of V-2′. -/
def ProvisionsE3 (π : Protocol E Msg) (ρE : EnvRep E C) (P : PRole E Msg) (m : Msg)
    (h : List (LCommit E C)) : Prop :=
  ∀ c ∈ h, ∀ cb S i q v acc hd,
    ProvEffWith (EnvProv ρE) P m (some cb) [hd.g] c.view c.steps S i q v acc (some hd) →
    ρE.ref v = some (.pending hd.h) ∧ NoEnvOn π hd.g c.steps ∧
    NoMove c.steps S (provEnds q acc (some hd) ++ [cb.dual])

/-- C6.4, steps 1–5 as one theorem (discovery, provisioning, environment), with every
    interaction through X-1. The chain of the proof:
    1. discovery: `A` reads at `jL` the answer `ok [gL]` to `lookup(nL)`; X-1 on the registry
       gives its lookup commit, and R-5 with R-5′ (PeerRetained: `P` owns the far end of every
       entry of `nL` in the registry's committed tables from the allocation of `A`'s registry
       channel through the answer; `LookupClean`) gives `gL` to `A` and `ḡL` to `P`, allocated
       there;
    2. retention: `A` keeps `gL` and `P` keeps `ḡL` up to `jP`, so H1 and H-resp of X-1 hold
       for the provisioning request;
    3. provisioning: `A` reads at `jP` through `gL` the answer `ok [g]` to `mP`; X-1 on `P`
       gives its provisioning commit with handover `g`, and V-1, V-2, V-2′ give the child, its
       data `v` (allowed by `Prov`, typed by SEM), and `ḡ = h` its handover end;
    4. environment: `A` delivers `d` over `g` at `j4`, the executor `B` holding `h` at `j5`
       accepts, and with the retention hypotheses `CompositionStmt` applies.
    No ownership that a step derives is assumed again: the hypotheses are the interactions
    observed by `A` and `B`, conformance, and retention. -/
def SystemStmt {N K : Type} (I : Instance E C) (T : I.T → Prop) (M0 : RawState4 U E C)
    (π : Protocol E Msg) (ρE : EnvRep E C) (Rg : RRole N K E Msg) (P : PRole E Msg) : Prop :=
  ∀ (tr : List (TrStep W X U E C)) creA creReg creP creB creR c0 j0 jL mL nL gL jP mP g j4 j5
    j d,
    RunHyp I.ℓ M0 tr → CanonAll tr →
    -- 1. discovery: the lookup and its answer (X-1 on the registry), R-5′
    X1Hyp I.ℓ M0 π Rg.Acc (Rg.Eff ρE) tr creA creReg c0 j0 jL mL [gL] →
    Rg.req mL = some (.lookup nL) → LookupClean Rg (hist creReg tr) →
    (∀ j', j0 ≤ j' → j' ≤ jL + 1 → ∀ q, EntryAt M0 Rg tr creReg j' nL q →
      OwnerIs M0 (stateAt M0 tr j') creP q.dual) →
    -- 2. retention of the bound channel
    Keeps M0 tr creA gL jP → Keeps M0 tr creP gL.dual jP → jL < jP →
    -- 3. provisioning: the request and its answer through `gL` (X-1 on the provider)
    ConformsOn (PContract π ρE P) creP tr → P.req mP →
    (∃ Λ lw u v μ, CommitAt tr jP creA Λ lw ∧ LStep.read gL u v ∈ lw ∧
      0 < Msgs.count μ v ∧ π.ans μ = some (mP, .ok [g])) →
    ProvisionsE3 π ρE P mP (hist creP tr) →
    ChildrenFor I T →
    (∀ j' Λ lw, CommitAt tr j' creP Λ lw → ConfCommitIn I T (stateAt M0 tr j') creP lw) →
    -- 4. delivery (H1, H2), acceptance (H3), retention
    jP < j4 → j4 < j5 → j5 < j →
    Keeps M0 tr creA g j →
    (∃ ΛA lwA r, CommitAt tr j4 creA ΛA lwA ∧ Delivery π g r d lwA ∧
      DeliveryStays lwA g r d ∧
      (match r with
       | some r0 => OwnerIs M0 (stateAt M0 tr j4) creR r0.dual
       | none => creR = creA)) →
    (∀ c ∈ hist creA (tr.take (j5 + 1)), c.idx ≠ j4 → c.idx ≤ j5 → NoEnvOn π g c.steps) →
    KeptByHolder M0 tr g.dual j → OwnerIs M0 (stateAt M0 tr j5) creB g.dual →
    ConformsOn (ChildOK π ρE) creB tr →
    (∃ ΛB lwB, CommitAt tr j5 creB ΛB lwB ∧ ρE.ref ΛB.priv = some (.pending g.dual) ∧
      ∀ ΛB', lviewAfter ΛB lwB = some ΛB' → ∃ d', ρE.ref ΛB'.priv = some (.endpoint d')) →
    Keeps M0 tr creR d.dual j → Keeps M0 tr creB d j → RefKept M0 ρE tr creB j5 j →
    -- conclusion: `B` was created by `P` with data allowed by `Prov` and typed, `A` and `B`
    -- are connected by `g`, and `B` has persistent access to `R`
    ∃ j2 v, j2 < jP ∧ (∃ Λi G, P.Prov Λi (some gL.dual) mP v G) ∧ TypedInit I v ∧
      (∃ b, (ids M0 (stateAt M0 tr (j2 + 1)).k.J).exec b = some creB ∧
        (stateAt M0 tr (j2 + 1)).k.M.2.lookup b = some v) ∧
      OwnerIs M0 (stateAt M0 tr j) creA g ∧ OwnerIs M0 (stateAt M0 tr j) creB g.dual ∧
      PersistentAccess M0 ρE (stateAt M0 tr j) creB creR d

end Entelia.Core
