/-
  Entelia-Core — Proofs: the system composition theorem (`spec/core.md`: the composition unit, steps 1–5)

  Discovery, provisioning and the environment compose, from the role theorems and the roles'
  contracts at the observation points:
  * the registry's and the provider's effect commits are found from their own ok-answers in
    their own retained histories (policy-conforming answers, policy conformance), with the accepted read;
  * discovery by lookup/R-5′ (`discovery_correctness`) connect the requester and the service by the looked-up
    channel; provisioned child/V-2 (`provisioning_correctness`) and counterparts and handover
    (`child_counterparts`) give the child, its data and the handover end; environment delivery
    (`environment_delivery_correctness`) gives the delivered endpoints; `composition_unit` gives the rest;
  * discovery feeds provisioning: the requester receives `gL` in the lookup commit, which
    precedes the provisioning commit (temporal order), and keeps it (retention), so it holds
    `gL` when the provider transfers `g` over `ḡL`;
  * the child is identified as `B` by retention of the handover end, and it is not the
    requester, whose identity exists before the provisioning commit allocates the child's.
  No message provenance is used: nothing is said of who wrote a request or reads an answer.
-/

import Entelia.Core.Contract.Proofs.CompositionUnit
import Entelia.Core.Contract.Proofs.Discovery
import Entelia.Core.Contract.Proofs.Provisioning
import Entelia.Core.Contract.Proofs.Counterparts
import Entelia.Core.Contract.Proofs.EnvironmentDelivery

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized

set_option linter.unusedSectionVars false

section System

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

/-- An entry of a history retained at `t` is a commit of its executor, made before `t`. -/
theorem retained_commitsAt {cre : ExecutorIdentity U} {tr : List (TraceStep W X U E C)} :
    ∀ (t : Nat) {c : CommittedExecution E C}, c ∈ retainedHistory cre (tr.take t) →
      CommitsAt tr c.traceIndex cre c.view c.steps ∧ c.traceIndex < t
  | 0, c, hc => by simp [retainedHistory, historyFrom] at hc
  | t + 1, c, hc => by
    cases hst : tr[t]? with
    | none =>
      have hle : tr.length ≤ t := by
        rcases Nat.lt_or_ge t tr.length with h | h
        · rw [List.getElem?_eq_getElem h] at hst; cases hst
        · exact h
      rw [List.take_of_length_le (by omega)] at hc
      obtain ⟨h1, h2⟩ := retained_commitsAt t (c := c) (by rwa [List.take_of_length_le hle])
      exact ⟨h1, by omega⟩
    | some st =>
      rw [retainedHistory_succ cre hst] at hc
      unfold historyStep at hc
      split at hc
      · rename_i c' w x n lw hl
        by_cases he : c' = cre
        · rw [if_pos he] at hc
          subst he
          cases hr : st.pre.right c' with
          | none =>
            rw [hr] at hc
            obtain ⟨h1, h2⟩ := retained_commitsAt t hc
            exact ⟨h1, by omega⟩
          | some r =>
            rw [hr] at hc
            rcases List.mem_append.1 hc with hc | hc
            · obtain ⟨h1, h2⟩ := retained_commitsAt t hc
              exact ⟨h1, by omega⟩
            · rw [List.mem_singleton] at hc
              subst hc
              exact ⟨⟨st, w, x, n, r, hst, hl, hr, rfl⟩, Nat.lt_succ_self _⟩
        · rw [if_neg he] at hc
          obtain ⟨h1, h2⟩ := retained_commitsAt t hc
          exact ⟨h1, by omega⟩
      · obtain ⟨h1, h2⟩ := retained_commitsAt t (List.mem_filter.1 hc).1
        exact ⟨h1, by omega⟩
      · obtain ⟨h1, h2⟩ := retained_commitsAt t hc
        exact ⟨h1, by omega⟩

/-- An endpoint has one owner, so one owning executor. -/
theorem ownerIs_unique {M0 : RawState4 U E C} {s : DEMState W X U E C} {cre cre' : ExecutorIdentity U}
    {p : Endpoint E} (h : OwnerIs M0 s cre p) (h' : OwnerIs M0 s cre' p) : cre = cre' := by
  obtain ⟨a, ha, ho⟩ := h
  obtain ⟨a', ha', ho'⟩ := h'
  rw [ho] at ho'
  cases ho'
  rw [ha] at ha'
  exact Option.some.inj ha'

/-- A transfer of `p` in a commit is by the executor that owns `p` at the commit's start. -/
theorem transfer_by_owner {ℓ : C → C → Prop} {M0 : RawState4 U E C} {tr : List (TraceStep W X U E C)}
    (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat}
    {cre : ExecutorIdentity U} {Λ : LocalView E C} {lw : List (LocalStep E C)} (hcom : CommitsAt tr t cre Λ lw)
    {i : Nat} {p q : Endpoint E} (hi : lw[i]? = some (.transfer p q)) {creO : ExecutorIdentity U}
    (hO : OwnerIs M0 (stateAt M0 tr t) creO p) : creO = cre := by
  have hne : lw ≠ [] := fun h0 => by simp [h0] at hi
  obtain ⟨a, tt, ha, hw, -, -, ⟨-, hrz⟩, -, -, -⟩ := coreRun_commit_realization hrun (hcan cre) hcom hne
  obtain ⟨t0, ht0, c, ht⟩ := hrz _ _ hi
  subst ht
  obtain ⟨hpre1, -, -, -⟩ := path_split hw ht0
  have hact : actor (applyPath (stateAt M0 tr t).k.M (tt.take i)) (GlobalStep.transfer p q c) = some a :=
    path_actor hw ht0
  obtain ⟨aO, haO, hownO⟩ := hO
  by_cases he : aO = a
  · subst he
    rw [ha] at haO
    exact (Option.some.inj haO).symm
  · have hk := path_owner_keep hpre1 he hownO
    have : ownerOf (applyPath (stateAt M0 tr t).k.M (tt.take i)) p = some a := hact
    rw [hk] at this
    exact absurd (Option.some.inj this) he

/-- The composition unit, steps 1–5 (`SystemComposition`). -/
theorem system_composition {N K : Type} (I : Instance E C) (T : I.T → Prop) (M0 : RawState4 U E C)
    (π : Protocol E Msg) (ρE : EnvironmentInterpretation E C) (Rg : Registry.Role N K E Msg)
    (P : Provider.Role E Msg) : SystemComposition (W := W) I T M0 π ρE Rg P := by
  intro tr creA creReg creP creB creR cb0 jL mL nL gL jP mP g j4 j5 j d hrun hcan hRc hreq
    ⟨moL, hansL⟩ hLC hPc hPreq ⟨moP, hansP⟩ hPC hKA hch hconf hP4 h45 h5j hAg hdel hH2 hKB hB5
    hconfB hacc hRd hBd hkept
  -- 1. discovery: the registry's own answer, grounded (policy-conforming answers), and discovery by lookup/R-5′
  have hdisc : ∃ jR, jR < jL ∧
      (∃ (ro : MessageOccurrence Msg), ∃ Λ, ReadOccurrence (retainedHistory creReg (tr.take jL)) ro cb0 ∧
        ro.message = mL ∧ viewAt (retainedHistory creReg (tr.take jL)) ro.step = some Λ ∧
        Rg.allow Λ cb0 mL) ∧
      OwnerIs M0 (stateAt M0 tr (jR + 1)) creA gL ∧ OwnerIs M0 (stateAt M0 tr (jR + 1)) creP gL.dual ∧
      gL.channel ∉ (stateAt M0 tr jR).k.M.1.L := by
    obtain ⟨ro, hr, hm, -, ⟨Λ, hv, hacc'⟩, k, cL, S, -, -, hk, hres⟩ :=
      hRc.2.2.1 moL cb0 mL [gL] hansL (Or.inl (by rw [hreq]; intro h; cases h))
    have hal : Rg.allow Λ cb0 mL := by
      rcases hacc' with ⟨-, hal⟩ | ⟨hnone, -⟩
      · exact hal
      · rw [hreq] at hnone; cases hnone
    have hlook : Registry.LookupEffect Rg mL cb0 [gL] cL.view cL.steps S := by
      rcases hres with hlook | ⟨_, _, _, _, hq, _⟩ | ⟨hN, _⟩ | ⟨hN, _⟩ | ⟨hnone, _⟩
      · exact hlook
      · rw [hreq] at hq; cases hq
      · cases hN
      · cases hN
      · rw [hreq] at hnone; cases hnone
    have hcL : cL ∈ retainedHistory creReg (tr.take jL) := List.mem_of_getElem? hk
    obtain ⟨hcomL, hltL⟩ := retained_commitsAt jL hcL
    obtain ⟨hAcb, hPent, hno⟩ := hLC cL hcL S hlook
    obtain ⟨n, hreqn, i, i', q, f, σ, hi, hent, hi', hNs, hS⟩ := hlook
    have hgL : gL = ⟨f, σ⟩ := (List.cons.inj hNs).1
    have hiS : i ∈ S := (hS i).2 (Or.inl rfl)
    have hi'S : i' ∈ S := (hS i').2 (Or.inr rfl)
    have hi'' : cL.steps[i']? = some (LocalStep.transfer gL cb0) := by rw [hgL]; exact hi'
    obtain ⟨h1, h2, h3⟩ := discovery_correctness (W := W) I.ℓ M0 Rg tr creReg cL.traceIndex cL.view
      cL.steps mL cb0 gL S n i i' q f σ creA creP hrun (hcan creReg) hcomL hreqn
      ⟨n, hreqn, i, i', q, f, σ, hi, hent, hi', hNs, hS⟩ hi hi'' hiS hi'S (hno i q f σ hi hiS) hAcb
      (hPent n q hreqn hent)
    exact ⟨cL.traceIndex, hltL, ⟨ro, Λ, hr, hm, hv, hal⟩, h1, h2, h3⟩
  obtain ⟨jR, hRL, hreadL, hAgR, hPgR, hfresh⟩ := hdisc
  -- 2. provisioning: the provider's own answer, grounded (policy-conforming answers)
  obtain ⟨ro, hr, hm, -, ⟨Λ, hv, hacc2⟩, k, cP, S, -, -, hk, i, q, v, acc, hand, heff⟩ :=
    hPc.1 moP gL.dual mP [g] hansP hPreq
  cases hand with
  | none => exact absurd heff.2.2.2.1 id
  | some hd =>
  have hcP : cP ∈ retainedHistory creP (tr.take jP) := List.mem_of_getElem? hk
  obtain ⟨hcomP, hltP⟩ := retained_commitsAt jP hcP
  obtain ⟨hLj2, hpend, hnoenv, hnoP, hnomv⟩ := hPC cP hcP S i q v acc hd heff
  -- discovery feeds provisioning: `A` got `gL` at `jR + 1 ≤ jL ≤ j2` and keeps it to `jP`
  have hRj2 : jR + 1 ≤ cP.traceIndex := Nat.le_trans hRL hLj2
  have hAgL' : OwnerIs M0 (stateAt M0 tr cP.traceIndex) creA gL :=
    hKA (jR + 1) cP.traceIndex hRj2 (Nat.le_of_lt hltP) hAgR
  have hAgL : OwnerIs M0 (stateAt M0 tr cP.traceIndex) creA gL.dual.dual := by
    rw [Endpoint.dual_dual]; exact hAgL'
  obtain ⟨-, -, hNg⟩ := heff.2.2.2.1
  have hg : g = hd.requesterEnd := (List.cons.inj hNg).1
  subst hg
  have hgh : hd.requesterEnd.dual = hd.childEnd := rfl
  -- Provisioned child, initial capabilities of a child: the child, its data, its endpoints
  obtain ⟨hprov, htyped, b, hbq, hbdom, hbv, hbown⟩ :=
    provisioning_correctness (W := W) I T M0 _ P tr creP cP.traceIndex cP.view cP.steps mP
      (some gL.dual) [hd.requesterEnd] S i q v acc (some hd) hrun (hcan creP) hcomP heff hch
      (hconf _ _ _ hcomP)
  -- Counterparts and handover: `A` receives the handover end
  obtain ⟨-, -, hhand⟩ := child_counterparts (W := W) I.ℓ M0 _ P tr creP cP.traceIndex cP.view
    cP.steps mP (some gL.dual) [hd.requesterEnd] S i q v acc (some hd) hrun (hcan creP) hcomP heff hnoP
  have hA1 : OwnerIs M0 (stateAt M0 tr (cP.traceIndex + 1)) creA hd.requesterEnd :=
    hhand hd gL.dual rfl rfl hnomv creA hAgL
  -- the child is `B`
  have hne : cP.steps ≠ [] := fun h0 => by have := heff.1; simp [h0] at this
  have hVP := stateAt_validE hrun cP.traceIndex
  have hVP1 := stateAt_validE hrun (cP.traceIndex + 1)
  have hbdom1 : b ∈ (stateAt M0 tr (cP.traceIndex + 1)).k.M.2.dom := FinMap.mem_dom_iff_exists.2 ⟨v, hbv⟩
  obtain ⟨cre0, hcre0⟩ : ∃ cre0, (identities M0 (stateAt M0 tr (cP.traceIndex + 1)).k.J).executor b = some cre0 :=
    Option.isSome_iff_exists.1 ((hVP1.2.2.2.2.1 b).2 hbdom1)
  have hB1 : OwnerIs M0 (stateAt M0 tr (cP.traceIndex + 1)) cre0 hd.childEnd :=
    ⟨b, hcre0, (hbown _).2 (Or.inr (Or.inr ⟨hd, rfl, rfl⟩))⟩
  have h24 : cP.traceIndex < j4 := Nat.lt_of_lt_of_le hltP hP4
  have h14 : cP.traceIndex + 1 ≤ j4 := h24
  have h15 : cP.traceIndex + 1 ≤ j5 := Nat.le_of_lt (Nat.lt_of_le_of_lt h14 h45)
  have h5j' : j5 ≤ j := Nat.le_of_lt h5j
  have h4j : j4 ≤ j := Nat.le_of_lt (Nat.lt_trans h45 h5j)
  have hB5' : OwnerIs M0 (stateAt M0 tr j5) cre0 hd.requesterEnd.dual :=
    hKB cre0 (cP.traceIndex + 1) j5 h15 h5j' hB1
  have hcre : cre0 = creB := ownerIs_unique hB5' hB5
  subst hcre
  -- `B`'s identity is allocated by the provisioning commit, so it is not `A`'s
  obtain ⟨_, _, -, -, -, hcm, -, -, -, -⟩ := coreRun_commit_realization hrun (hcan creP) hcomP hne
  obtain ⟨_, ⟨_, _, _⟩, _, hJP, _⟩ := hcm
  have hAB : creA ≠ cre0 := by
    intro he
    have hid := hcre0
    rw [identities_commit hJP] at hid
    rcases idPath_exec_cases hid with h1 | ⟨mB, h1⟩
    · have : ((identities M0 (stateAt M0 tr cP.traceIndex).k.J).executor b).isSome = true := by rw [h1]; rfl
      exact hbdom ((hVP.2.2.2.2.1 b).1 this)
    · obtain ⟨a0, ha0, -⟩ := hAgL
      rw [he, h1] at ha0
      exact Nat.not_succ_le_self _ (alloc_le_length ha0)
  -- Environment delivery: the delivered endpoints
  obtain ⟨ΛA, lwA, r, hcomA, hdelv, hund, hRr⟩ := hdel
  have hB4 : OwnerIs M0 (stateAt M0 tr j4) cre0 hd.requesterEnd.dual :=
    hKB cre0 (cP.traceIndex + 1) j4 h14 h4j hB1
  have hnomove : ∀ t ∈ lwA, ¬ Moves hd.requesterEnd.dual t := by
    intro t ht hmv
    cases t with
    | transfer p q' =>
      obtain ⟨i0, hi0⟩ := List.mem_iff_getElem?.1 ht
      have hmv' : p = hd.requesterEnd.dual := hmv
      subst hmv'
      exact hAB (transfer_by_owner hrun hcan hcomA hi0 hB4).symm
    | close e =>
      have hmv' : e = hd.requesterEnd.channel := hmv
      exact (hund _ ht).2.1 hmv'
    | _ => exact hmv
  obtain ⟨hR1, hBd1⟩ := environment_delivery_correctness (W := W) I.ℓ M0 π tr creA creR cre0 j4 ΛA lwA
    hd.requesterEnd r d hrun (hcan creA) hcomA hdelv hund hRr hB4
  have hBd1' := hBd1 hnomove
  -- The composition unit steps 2–5
  have hnoP' : NoOtherMove cP.steps S (Provider.providerEnds q acc (some hd) ++ [gL.dual.dual]) := by
    intro j' t h1 h2 r0 hr0
    refine hnoP j' t h1 h2 r0 ?_
    rcases List.mem_append.1 hr0 with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  obtain ⟨-, hAj, hBj, hPA⟩ := composition_unit (W := W) I.ℓ M0 π ρE P tr creA creP cre0 creR
    cP.traceIndex j4 j5 j gL.dual v hd d hrun hcan hAgL
    ⟨h24, h45, h5j, ⟨cP.view, cP.steps, mP, S, i, q, acc, hcomP, heff, hpend, hnoenv, hnoP',
      ⟨b, hcre0, hbq⟩⟩,
     fun t h1 h2 => hAg (cP.traceIndex + 1) t h1 h2 hA1, ⟨ΛA, lwA, r, hcomA, hdelv, hund, hRr⟩,
     fun c hc h1 _ h3 => hH2 c hc h1 h3, fun t h1 h2 => hKB cre0 (cP.traceIndex + 1) t h1 h2 hB1,
     hconfB, hacc, fun t h1 h2 => hRd (j4 + 1) t h1 h2 hR1,
     fun t h1 h2 => hBd (j4 + 1) t h1 h2 hBd1', hkept⟩
  obtain ⟨Λi, -, hp⟩ := hprov
  exact ⟨jR, cP.traceIndex, v, hRL, hLj2, hltP, hreadL, hAgR, hPgR, hfresh, hAgL',
    ⟨ro, Λ, hr, hm, hv, hacc2⟩, ⟨Λi, _, hp⟩, htyped,
    ⟨b, hcre0, hbdom, hbv⟩, hAj, hBj, hPA⟩

end System

end Entelia.Core
