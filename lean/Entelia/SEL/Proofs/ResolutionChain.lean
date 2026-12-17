/-
  Entelia-SEL — Proofs: resolution correctness (c) along the forwarding chain (`spec/sel.md`:
  hierarchical resolution)

  The chain-level derivation, from the single-hop results (`resolve_answer_provenance`,
  `forward_key_unique`), call correspondence (`call_correspondence`) and message provenance
  (`read_written`), with Core's `MessageOccurrence` and no other occurrence model.

  * `read_call_eq` (request correspondence): under the requester's caller discipline on `c`, every
    call with key `κ` read through `c̄` in any retained commit carries the requester's request.
    Message provenance traces the read back to a retained write through `c`.
  * `forward_caller` (the complete caller discipline on a forwarding channel `d`, the key uniqueness
    of call correspondence): the registry's own forward-key uniqueness (`forward_key_unique`) plus
    the channel facts: every retained commit writing a call through `d` is the registry's, has `d`
    as its environment endpoint, and writes a resolve request (`hch`, retention along the chain with the registry's
    channel use). Then every call with the forward's key through `d` is the forwarded request.
  * `resolve_provenance` (resolution correctness (c)): by induction on the budget. Each hop is
    `resolve_answer_provenance`. A passed-on binding's forward is for the same name with budget one
    less (`read_call_eq`). The upstream answer read through `d` was written by a replier that read
    the forwarded request through `d̄` (call correspondence with `forward_caller`). That replier is
    a conforming registry (`hup`, upstream conformance), so the next hop applies.

  The conclusion `ResolveProvenance` is the statement of resolution correctness (c). At every hop
  the request was accepted. The last registry has the name in its table and supplies a fresh
  binding. Each earlier one has no entry and `Fwd`, forwards the request with budget one less (key
  recorded), and passes the binding down by a transfer over its requester end in the commit that
  reads the upstream answer. A budget-`k` request therefore has at most `k` passing hops.
-/

import Entelia.SEL.Proofs.BindingProvenance
import Entelia.SEL.Proofs.CallCorrespondence

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

section Run

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop} {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)}
variable {tr : List (TraceStep W X U (ChannelName E0 X) (MessageMultiset Msg))}
variable {N K Key Req : Type}

namespace StandardRegistry

/-- Resolution correctness (c), the conclusion: the binding `g` that `S` answers through `cb` to the
    request with key `κ` for `resolve(n, k)` is, at the end of a chain of at most `k` passing hops,
    a fresh binding by a registry with `n` in its table. At every hop the request was accepted. Each
    passing hop had no entry for `n` and `Fwd`, forwarded `resolve(n, k - 1)` under a recorded key,
    read the upstream answer naming `g₀` through its environment endpoint `d`, and passed `g₀` (or a
    dup across it) over `cb` in the commit that read it. -/
inductive ResolveProvenance (Rs : ExecutorIdentity U → StandardRegistry N K E Msg Key Req)
    (hist : ExecutorIdentity U → List (CommittedExecution E C)) :
    ExecutorIdentity U → Endpoint E → Key → N → Nat → Endpoint E → Prop
  | fresh {S : ExecutorIdentity U} {cb : Endpoint E} {κ : Key} {n : N} {k : Nat} {g : Endpoint E}
      (cm : CommittedExecution E C) :
      (∃ ro q, ReadOccurrence (hist S) ro cb ∧ (Rs S).protocol.call ro.message = some (κ, q) ∧
        (Rs S).resolve q = some (n, k) ∧ ∃ Λ, viewAt (hist S) ro.step = some Λ ∧ (Rs S).resolveAccepts Λ cb q) →
      cm ∈ hist S → (∃ (j : Nat), cm.steps[j]? = some (LocalStep.transfer g cb)) →
      (∃ (i : Nat), ∃ e f σ, cm.steps[i]? = some (LocalStep.duplicate e f σ) ∧ g = ⟨f, σ⟩ ∧
        ((Rs S).core.entry cm.view.data n = some e ∨
          ∃ Λ', commitFinalView cm = some Λ' ∧ (Rs S).core.entry Λ'.data n = some e)) →
      ResolveProvenance Rs hist S cb κ n k g
  | passed {S S' : ExecutorIdentity U} {cb d : Endpoint E} {κ κ' : Key} {n : N} {k : Nat} {g g₀ : Endpoint E}
      (cm cm₀ : CommittedExecution E C) :
      (∃ ro q, ReadOccurrence (hist S) ro cb ∧ (Rs S).protocol.call ro.message = some (κ, q) ∧
        (Rs S).resolve q = some (n, k + 1) ∧ ∃ Λ, viewAt (hist S) ro.step = some Λ ∧ (Rs S).resolveAccepts Λ cb q) →
      cm ∈ hist S → (∃ (j : Nat), cm.steps[j]? = some (LocalStep.transfer g cb)) →
      (Rs S).ρE.registryRef cm.view.data = some (.endpoint d) →
      (∃ μ, (Rs S).protocol.reply μ = some (κ', .ok (.bound g₀)) ∧ ReadsMessage cm d μ) →
      (g = g₀ ∨ ∃ (i : Nat), ∃ f σ, cm.steps[i]? = some (LocalStep.duplicate g₀ f σ) ∧ g = ⟨f, σ⟩) →
      cm₀ ∈ hist S →
      (∃ wo ro₀, (Rs S).ForwardWrite cm₀ d wo κ' n k ∧ (Rs S).ResolveRead cm₀ cb ro₀ κ n (k + 1) ∧
        (Rs S).core.entry cm₀.view.data n = none ∧ (Rs S).fwd cm₀.view cb n) →
      ResolveProvenance Rs hist S' d.dual κ' n k g₀ →
      ResolveProvenance Rs hist S cb κ n (k + 1) g

/-- A read occurrence of a history is a read step of one of its commits. -/
theorem readOccurrence_step {h : List (CommittedExecution E C)} {ro : MessageOccurrence Msg} {cb : Endpoint E}
    (hro : ReadOccurrence h ro cb) :
    ∃ c ∈ h, ∃ (i : Nat), ∃ u v, c.steps[i]? = some (LocalStep.read cb u v) ∧
      0 < MessageMultiset.count ro.message v := by
  obtain ⟨u, v, hs, hcopy⟩ := hro
  obtain ⟨c, hc, hcs⟩ := step_of_stepAt hs
  exact ⟨c, mem_of_getElem?_some hc, _, u, v, hcs, Nat.lt_of_le_of_lt (Nat.zero_le _) hcopy⟩

/-- **Request correspondence**: under the requester's caller discipline on `c̄.dual`, a call
    with key `κ` read through `c̄` by any retained commit carries the requester's request. -/
theorem read_call_eq (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat} (ht : t ≤ tr.length)
    {Res : Type} {P : Call.Protocol Msg Key Req Res} {cb : Endpoint E} {κ : Key} {q : Req}
    (hC3 : ∀ cre, ∀ c ∈ retainedHistory cre (tr.take t), ∀ (i : Nat), ∀ u v μ q',
      c.steps[i]? = some (LocalStep.write cb.dual u v) → 0 < MessageMultiset.count μ v → P.call μ = some (κ, q') → q' = q)
    {cre : ExecutorIdentity U} {c : CommittedExecution E C} (hc : c ∈ retainedHistory cre (tr.take t))
    {i : Nat} {u v : C} {μ : Msg} (hi : c.steps[i]? = some (LocalStep.read cb u v)) (hμ : 0 < MessageMultiset.count μ v)
    {q₁ : Req} (hcall : P.call μ = some (κ, q₁)) : q₁ = q := by
  obtain ⟨creW, c', hc', i0, u0, v0, hi0, hμ0⟩ := read_written hrun hcan ht hc hi hμ
  exact hC3 creW c' hc' i0 u0 v0 μ q₁ hi0 hμ0 hcall

/-- **The caller discipline on a forwarding channel** (the key uniqueness of call correspondence, on
    `d`): if every retained commit writing a call through `d` is a commit of `S` with environment
    endpoint `d`, writing a resolve request (`hch`), then every call with the key `κ'` of a forward
    of `S` through `d` carries that forward's request. The registry's part is `forward_key_unique`. -/
theorem forward_caller {t : Nat} {S : ExecutorIdentity U} {R : StandardRegistry N K E Msg Key Req}
    (hF : R.ForwardRule (retainedHistory S (tr.take t))) {d : Endpoint E}
    (hch : ∀ cre, ∀ c ∈ retainedHistory cre (tr.take t), ∀ (i : Nat), ∀ u v μ κ q,
      c.steps[i]? = some (LocalStep.write d u v) → 0 < MessageMultiset.count μ v → R.protocol.call μ = some (κ, q) →
        cre = S ∧ R.ρE.registryRef c.view.data = some (.endpoint d) ∧ ∃ n k, R.resolve q = some (n, k))
    {k₀ : Nat} {cm₀ : CommittedExecution E C} (hk₀ : (retainedHistory S (tr.take t))[k₀]? = some cm₀)
    {d₀ : Endpoint E} {wo : MessageOccurrence Msg} {κ' : Key} {n : N} {k : Nat} (hfw : R.ForwardWrite cm₀ d₀ wo κ' n k)
    {qf : Req} (hqf : R.protocol.call wo.message = some (κ', qf)) :
    ∀ cre, ∀ c ∈ retainedHistory cre (tr.take t), ∀ (i : Nat), ∀ u v μ q',
      c.steps[i]? = some (LocalStep.write d u v) → 0 < MessageMultiset.count μ v → R.protocol.call μ = some (κ', q') →
        q' = qf := by
  intro cre c hc i u v μ q' hi hμ hcall
  obtain ⟨hcre, hd, n', k', hr⟩ := hch cre c hc i u v μ κ' q' hi hμ hcall
  subst hcre
  obtain ⟨j, hj⟩ := exists_getElem?_of_mem hc
  have hfw' : R.ForwardWrite c d ⟨(0, i), μ, 0⟩ κ' n' k' :=
    ⟨hd, ⟨rfl, u, v, by simp [stepAt, hi], hμ⟩, q', hcall, hr⟩
  obtain ⟨-, hmo⟩ := forward_key_unique hF hj hk₀ hfw' hfw
  have hm : μ = wo.message := congrArg MessageOccurrence.message hmo
  rw [hm, hqf] at hcall
  injection hcall with hcall
  injection hcall with _ hcall
  exact hcall.symm

/-- **The forwarding endpoint is the answer's endpoint**: under the channel facts on `d` (`hch`), if
    some retained commit reads through `d̄` a call with the key `κ'` of a forward of `S` written
    through `d₀`, then `d₀ = d`. Message provenance traces the read to a retained write through `d`,
    `hch` makes it a forward of `S`, and `forward_key_unique` identifies it with the recorded
    forward, step included. -/
theorem forward_endpoint_eq (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat}
    (ht : t ≤ tr.length) {S : ExecutorIdentity U} {R : StandardRegistry N K E Msg Key Req}
    (hF : R.ForwardRule (retainedHistory S (tr.take t))) {d : Endpoint E}
    (hch : ∀ cre, ∀ c ∈ retainedHistory cre (tr.take t), ∀ (i : Nat), ∀ u v μ κ q,
      c.steps[i]? = some (LocalStep.write d u v) → 0 < MessageMultiset.count μ v → R.protocol.call μ = some (κ, q) →
        cre = S ∧ R.ρE.registryRef c.view.data = some (.endpoint d) ∧ ∃ n k, R.resolve q = some (n, k))
    {k₀ : Nat} {cm₀ : CommittedExecution E C} (hk₀ : (retainedHistory S (tr.take t))[k₀]? = some cm₀)
    {d₀ : Endpoint E} {wo : MessageOccurrence Msg} {κ' : Key} {n : N} {k : Nat} (hfw : R.ForwardWrite cm₀ d₀ wo κ' n k)
    {cre : ExecutorIdentity U} {c : CommittedExecution E C} (hc : c ∈ retainedHistory cre (tr.take t))
    {i : Nat} {u v : C} {μ : Msg} (hi : c.steps[i]? = some (LocalStep.read d.dual u v))
    (hμ : 0 < MessageMultiset.count μ v) {q : Req} (hcall : R.protocol.call μ = some (κ', q)) : d₀ = d := by
  obtain ⟨creW, c', hc', i0, u0, v0, hi0, hμ0⟩ := read_written hrun hcan ht hc hi hμ
  rw [Endpoint.dual_dual] at hi0
  obtain ⟨hcre, hd, n', k', hr⟩ := hch creW c' hc' i0 u0 v0 μ κ' q hi0 hμ0 hcall
  subst hcre
  obtain ⟨j, hj⟩ := exists_getElem?_of_mem hc'
  have hfw' : R.ForwardWrite c' d ⟨(0, i0), μ, 0⟩ κ' n' k' :=
    ⟨hd, ⟨rfl, u0, v0, by simp [stepAt, hi0], hμ0⟩, q, hcall, hr⟩
  obtain ⟨hjk, hmo⟩ := forward_key_unique hF hj hk₀ hfw' hfw
  subst hjk
  rw [hj] at hk₀
  injection hk₀ with hcc
  subst hcc
  obtain ⟨-, ⟨-, dd, vv, hs, -⟩, -⟩ := hfw
  rw [← hmo] at hs
  simp [stepAt, hi0] at hs
  exact hs.1.symm

/-- **Resolution correctness (c) (attenuation and provenance along the chain).** In a Concrete
    Execution Model run with canonical names, at trace index `t`, let `Reg` be a set of executors
    each a conforming standard registry `Rs S` (on its retained history, linked from data with no
    outstanding forward), all sharing the call protocol `P` and the resolve decoder `res`. Assume
    * (upstream conformance, `hup`) every replier through the far end `d̄` of a conforming registry's
      environment endpoint `d` is a conforming registry;
    * (retention along the chain and the registry's channel use, `hch`) every retained commit writing a call through
      such a `d` is the registry's, with `d` as its environment endpoint, writing a resolve
      request;
    * the requester's caller discipline on `c̄.dual` for its key `κ` and request `resolve(n, k)`.
    Then every ok-binding answer `S ∈ Reg` writes through `c̄` for key `κ` has
    `ResolveProvenance`: at most `k` passing hops, ending in a fresh binding by a registry with
    `n` in its table. -/
theorem resolve_provenance (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesAll tr) {t : Nat} (ht : t ≤ tr.length)
    (P : Call.Protocol Msg Key Req (Resolution E)) (res : Req → Option (N × Nat))
    (Rs : ExecutorIdentity U → StandardRegistry N K E Msg Key Req) (Reg : ExecutorIdentity U → Prop)
    (hP : ∀ S, (Rs S).protocol = P) (hres : ∀ S, (Rs S).resolve = res)
    (hreg : ∀ S, Reg S → ∃ v, Linked (some v) (retainedHistory S (tr.take t)) ∧ (Rs S).ForwardEmpty v ∧
      (Rs S).Contract (retainedHistory S (tr.take t)))
    (hup : ∀ S, Reg S → ∀ cm ∈ retainedHistory S (tr.take t), ∀ d,
      (Rs S).ρE.registryRef cm.view.data = some (.endpoint d) →
      ∀ cre, ∀ c ∈ retainedHistory cre (tr.take t), ∀ (i : Nat), ∀ u v μ κ out,
        c.steps[i]? = some (LocalStep.write d.dual u v) → 0 < MessageMultiset.count μ v →
          P.reply μ = some (κ, out) → Reg cre)
    (hch : ∀ S, Reg S → ∀ cm ∈ retainedHistory S (tr.take t), ∀ d,
      (Rs S).ρE.registryRef cm.view.data = some (.endpoint d) →
      ∀ cre, ∀ c ∈ retainedHistory cre (tr.take t), ∀ (i : Nat), ∀ u v μ κ q,
        c.steps[i]? = some (LocalStep.write d u v) → 0 < MessageMultiset.count μ v → P.call μ = some (κ, q) →
          cre = S ∧ (Rs S).ρE.registryRef c.view.data = some (.endpoint d) ∧ ∃ n k, res q = some (n, k)) :
    ∀ (k : Nat) (S : ExecutorIdentity U) (cb : Endpoint E) (κ : Key) (n : N) (g : Endpoint E) (q : Req)
      (mo : MessageOccurrence Msg), Reg S → WriteOccurrence (retainedHistory S (tr.take t)) mo cb →
      P.reply mo.message = some (κ, .ok (.bound g)) → res q = some (n, k) →
      (∀ cre, ∀ c ∈ retainedHistory cre (tr.take t), ∀ (i : Nat), ∀ u v μ q',
        c.steps[i]? = some (LocalStep.write cb.dual u v) → 0 < MessageMultiset.count μ v →
          P.call μ = some (κ, q') → q' = q) →
      ResolveProvenance Rs (fun S => retainedHistory S (tr.take t)) S cb κ n k g := by
  intro k
  induction k with
  | zero =>
    intro S cb κ n g q mo hS hw hr hq hC3
    obtain ⟨v, hl, hv, hC⟩ := hreg S hS
    have hr' : (Rs S).protocol.reply mo.message = some (κ, .ok (.bound g)) := by rw [hP]; exact hr
    obtain ⟨ro, q₁, n₁, k₁, hro, hcall, hres1, -, hacc, cm, hcm, htr, hcase⟩ :=
      resolve_answer_provenance hl hv hC hw hr'
    obtain ⟨c, hc, i, u, v', hi, hμ⟩ := readOccurrence_step hro
    have hq1 : q₁ = q := read_call_eq hrun hcan ht hC3 hc hi hμ (by rw [← hP S]; exact hcall)
    subst hq1
    rw [hres, hq] at hres1
    injection hres1 with hres1
    injection hres1 with hn hk
    subst hn hk
    have hacc' : ∃ ro q', ReadOccurrence (retainedHistory S (tr.take t)) ro cb ∧
        (Rs S).protocol.call ro.message = some (κ, q') ∧ (Rs S).resolve q' = some (n, 0) ∧
        ∃ Λ, viewAt (retainedHistory S (tr.take t)) ro.step = some Λ ∧ (Rs S).resolveAccepts Λ cb q' :=
      ⟨ro, q₁, hro, hcall, by rw [hres]; exact hq, hacc⟩
    rcases hcase with hloc | ⟨g₀, d, κ', μ, hd, hrep, hrd, hg, k₀, cm₀, hlt, hk₀, hrec⟩
    · exact .fresh cm hacc' (mem_of_getElem?_some hcm) htr hloc
    · obtain ⟨d₀, wo, n₂, k₂, ro₀, hfw, ⟨⟨-, hro₀⟩, q₂, hcall₂, hres₂⟩, -, -⟩ := hrec
      obtain ⟨c₀, hc₀, i₀, u₀, v₀, hi₀, hμ₀⟩ := readOccurrence_step hro₀
      simp only [List.mem_singleton] at hc₀
      subst hc₀
      have hq2 : q₂ = q₁ := read_call_eq hrun hcan ht hC3 (mem_of_getElem?_some hk₀) hi₀ hμ₀
        (by rw [← hP S]; exact hcall₂)
      subst hq2
      rw [hres, hq] at hres₂
      injection hres₂ with hres₂
      injection hres₂ with _ hk2
      cases hk2
  | succ k ih =>
    intro S cb κ n g q mo hS hw hr hq hC3
    obtain ⟨v, hl, hv, hC⟩ := hreg S hS
    have hr' : (Rs S).protocol.reply mo.message = some (κ, .ok (.bound g)) := by rw [hP]; exact hr
    obtain ⟨ro, q₁, n₁, k₁, hro, hcall, hres1, -, hacc, cm, hcm, htr, hcase⟩ :=
      resolve_answer_provenance hl hv hC hw hr'
    obtain ⟨c, hc, i, u, v', hi, hμ⟩ := readOccurrence_step hro
    have hq1 : q₁ = q := read_call_eq hrun hcan ht hC3 hc hi hμ (by rw [← hP S]; exact hcall)
    subst hq1
    rw [hres, hq] at hres1
    injection hres1 with hres1
    injection hres1 with hn hk
    subst hn hk
    rcases hcase with hloc | ⟨g₀, d, κ', μ, hd, hrep, hrd, hg, k₀, cm₀, hlt, hk₀, hrec⟩
    · exact .fresh cm ⟨ro, q₁, hro, hcall, by rw [hres]; exact hq, hacc⟩ (mem_of_getElem?_some hcm) htr hloc
    · obtain ⟨d₀, wo, n₂, k₂, ro₀, hfw, hrr, hent, hfwd⟩ := hrec
      have hrr0 := hrr
      obtain ⟨⟨-, hro₀⟩, q₂, hcall₂, hres₂⟩ := hrr0
      obtain ⟨c₀, hc₀, i₀, u₀, v₀, hi₀, hμ₀⟩ := readOccurrence_step hro₀
      simp only [List.mem_singleton] at hc₀
      subst hc₀
      have hq2 : q₂ = q₁ := read_call_eq hrun hcan ht hC3 (mem_of_getElem?_some hk₀) hi₀ hμ₀
        (by rw [← hP S]; exact hcall₂)
      subst hq2
      rw [hres, hq] at hres₂
      injection hres₂ with hres₂
      injection hres₂ with hn2 hk2
      injection hk2 with hk2
      subst hn2 hk2
      -- the forwarded request
      have hfw0 := hfw
      obtain ⟨-, -, qf, hqf, hresf⟩ := hfw0
      have hfw' := hfw
      -- Call correspondence across the forwarding channel `d`
      have hcmS := mem_of_getElem?_some hcm
      have hchS : ∀ cre, ∀ c ∈ retainedHistory cre (tr.take t), ∀ (i : Nat), ∀ u v μ κ q,
          c.steps[i]? = some (LocalStep.write d u v) → 0 < MessageMultiset.count μ v →
            (Rs S).protocol.call μ = some (κ, q) →
              cre = S ∧ (Rs S).ρE.registryRef c.view.data = some (.endpoint d) ∧
                ∃ n k, (Rs S).resolve q = some (n, k) := by
        intro cre c hc i u v μ κ q hi hμ hcl
        rw [hP] at hcl
        obtain ⟨h1, h2, n, k, h3⟩ := hch S hS cm hcmS d hd cre c hc i u v μ κ q hi hμ hcl
        exact ⟨h1, h2, n, k, by rw [hres]; exact h3⟩
      have hC3d := forward_caller hC.forward hchS hk₀ hfw' hqf
      obtain ⟨iμ, uμ, vμ, hiμ, hμμ⟩ := hrd
      obtain ⟨creS, mo', ro', hw', hrep', hro', hcallr, -, -, -⟩ :=
        call_correspondence (W := W) ℓ M0 P tr t d κ' qf (.bound g₀)
          (fun cre => (Rs cre).resolveAccepts) (fun cre => (Rs cre).ResolveResult d.dual) hrun hcan ht
          ⟨S, cm, hcmS, iμ, uμ, vμ, μ, hiμ, hμμ, by rw [← hP S]; exact hrep⟩
          (fun cre c hc i u v μ' out hi hμ' hrep'' => by
            obtain ⟨_, _, _, hCc⟩ := hreg cre (hup S hS cm hcmS d hd cre c hc i u v μ' κ' out hi hμ' hrep'')
            have := hCc.resolve d.dual
            rw [hP cre] at this
            exact this)
          (fun cre c hc i u v μ' q' hi hμ' hcl => hC3d cre c hc i u v μ' q' hi hμ' (by rw [hP]; exact hcl))
      -- the replier is a conforming registry
      obtain ⟨dw, vw, hsw, hcw⟩ := hw'
      obtain ⟨cw, hcwi, hcws⟩ := step_of_stepAt hsw
      have hS' : Reg creS := hup S hS cm hcmS d hd creS cw (mem_of_getElem?_some hcwi) _ dw vw mo'.message κ'
        (.ok (.bound g₀)) hcws (Nat.lt_of_le_of_lt (Nat.zero_le _) hcw) hrep'
      have hnext := ih creS d.dual κ' n g₀ qf mo' hS' ⟨dw, vw, hsw, hcw⟩ hrep' (by rw [← hres S]; exact hresf)
        (fun cre c hc i u v μ' q' hi hμ' hcl => by
          rw [Endpoint.dual_dual] at hi
          exact hC3d cre c hc i u v μ' q' hi hμ' (by rw [hP]; exact hcl))
      -- the forward was written through `d`, the endpoint its answer is read through
      obtain ⟨cr, hcr, ir, ur, vr, hir, hμr⟩ := readOccurrence_step hro'
      have hd0 : d₀ = d := forward_endpoint_eq hrun hcan ht hC.forward hchS hk₀ hfw' hcr hir hμr
        (by rw [hP]; exact hcallr)
      subst hd0
      exact .passed cm c₀ ⟨ro, q₂, hro, hcall, by rw [hres]; exact hq, hacc⟩ hcmS htr hd
        ⟨μ, hrep, iμ, uμ, vμ, hiμ, hμμ⟩ hg (mem_of_getElem?_some hk₀)
        ⟨wo, ro₀, hfw', hrr, hent, hfwd⟩ hnext

end StandardRegistry

end Run

end Entelia.SEL
