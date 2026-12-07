/-
  Entelia-Core — Contracts: registry and provider roles in one executor (`spec/core.md` C5.1)

  A registry's role already contains its provider part: `Registry.Acceptance` judges a
  provisioning request by the provider part's `accepts`, and `Registry.Result` by its
  `ProvisioningResult`. So contract R on a registry's retained history gives contract P for
  its provider part on the same history, when no message is both a registry request and a
  provisioning request (approved 2026-12-07 as a sufficient hypothesis of this theorem only).
  A role whose two request classes overlap is legal; its contract P is then shown directly.
  No new definition: one executor, one history, the two existing contracts.
-/

import Entelia.Core.Contract.Registry

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM

set_option linter.unusedSectionVars false

variable {E C : Type} [DecidableEq E] [CommMonoid C]
variable {Msg : Type} [DecidableEq Msg]

namespace Registry

variable {N K : Type}

/-- C5.1, registry and provider roles together: contract R for a registry gives contract P for
    its provider part on the same retained history, when the provider part's requests are not
    registry requests. -/
theorem provider_of_registry {R : Role N K E Msg} {π : Protocol E Msg}
    {ρE : EnvironmentInterpretation E (MessageMultiset Msg)} {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop}
    {h : List (CommittedExecution E (MessageMultiset Msg))} (hR : Contract R π ρE ℓ h)
    (hdis : ∀ m, R.provider.isRequest m → R.request m = none) :
    Provider.Contract π ρE R.provider h := by
  obtain ⟨-, -, hX1, hX2⟩ := hR
  refine ⟨fun mo cb m Ns ha hc => ?_, fun v hv hc => hX2 v hv (.inr hc)⟩
  have hn := hdis m hc
  obtain ⟨ro, hr, hm, hle, ⟨Λ, hv, hacc⟩, k, c, S, h1, h2, hk, hres⟩ := hX1 mo cb m Ns ha (.inr hc)
  refine ⟨ro, hr, hm, hle, ⟨Λ, hv, ?_⟩, k, c, S, h1, h2, hk, ?_⟩
  · rcases hacc with ⟨hne, -⟩ | ⟨-, -, ha'⟩
    · exact absurd hn hne
    · exact ha'
  · rcases hres with ⟨n, hq, -⟩ | ⟨n, κ, i, q, hq, -⟩ | ⟨-, n, f, hq, -⟩ | ⟨-, n, hq, -⟩ |
        ⟨-, -, hp⟩
    · rw [hn] at hq; cases hq
    · rw [hn] at hq; cases hq
    · rw [hn] at hq; cases hq
    · rw [hn] at hq; cases hq
    · exact hp

end Registry

end Entelia.Core
