/-
  Entelia-SEL — the standard registry witness: listing and member listing (the standard registry, discovery
  by descriptions and listing)

  The same program `registryProgram` answers `list(φ)` with a listing of its table and
  descriptions, sound and complete over the table (`ListingContract`, discovery by descriptions and listing
  the listing contract), and `members` through an admin end with exactly its member records
  (`MembersListed`). The listing's table is the Core part's table (`TableAgrees`), so listing speaks of the
  table lookups and resolves bind from. The listing and `members` replies are told apart from every other
  message the witness writes by `Replies` (a protocol interpretation, like `Messages`), so the response
  contracts of the protocols the registry answers on the same ends do not constrain each other's replies.
-/
import Entelia.SEL.Witness.StandardRegistryCore

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized Entelia.Core
open Entelia.Core.Witness

set_option linter.unusedSectionVars false

namespace Witness

variable {N K E Msg Key Req Dsc : Type} [DecidableEq N] [DecidableEq E] [DecidableEq Msg] [DecidableEq Key]

local notation "C" => MessageMultiset Msg

theorem entryOf_some_of_mem {n : N} {p : Endpoint E} :
    ∀ {l : List (N × Endpoint E)}, (n, p) ∈ l → ∃ g, entryOf n l = some g
  | [], h => absurd h List.not_mem_nil
  | (a, q) :: l, h => by
    by_cases ha : a = n
    · subst ha; exact ⟨q, by simp [entryOf]⟩
    · rcases List.mem_cons.1 h with h | h
      · simp only [Prod.mk.injEq] at h; exact absurd h.1.symm ha
      · obtain ⟨g, hg⟩ := entryOf_some_of_mem h
        exact ⟨g, by simp only [entryOf, ha, ↓reduceIte]; exact hg⟩

theorem entryOf_mem {n : N} {g : Endpoint E} : ∀ {l : List (N × Endpoint E)}, entryOf n l = some g → (n, g) ∈ l
  | [], h => by simp [entryOf] at h
  | (a, q) :: l, h => by
    by_cases ha : a = n
    · subst ha; simp only [entryOf, ↓reduceIte, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · simp only [entryOf, ha, ↓reduceIte] at h; exact List.mem_cons_of_mem _ (entryOf_mem h)

namespace StandardRegistryWitness

variable {W : StandardRegistryWitness N K E Msg Key Req Dsc} {I : Instance E (MessageMultiset Msg)} {τ : I.T}

variable (W) in
/-- Discovery by descriptions and listing: the witness as a describing registry: the Core part's table, the
    descriptions of its state, listing filters as decidable predicates on `Name × Desc_⊥`. -/
def describing : Describing E Msg N Dsc (N → Option Dsc → Bool) (N → Option Dsc → Bool) (List (N × Option Dsc)) where
  entry d n := W.registry.core.entry d n
  description d n := (W.decode d).bind (fun x => findKey n x.descriptions)
  listRequest φ := some φ
  selects φ n δ := φ n δ = true
  listing L := some L

/-- Discovery by descriptions and listing, one table: the listing reads the table lookups and resolves bind
from. -/
theorem describing_table : W.describing.TableAgrees W.registry.core.entry := fun _ _ => rfl

variable (W) in
/-- The listing and `members` replies are the witness's listing and `members` messages only:
    no other message it writes decodes as one. -/
structure Replies : Prop where
  list_list : ∀ κ L, W.listProtocol.reply (W.listReplyMessage κ L) = some (κ, .ok L)
  list_reply : ∀ κ out, W.listProtocol.reply (W.replyMessage κ out) = none
  list_call : ∀ κ q, W.listProtocol.reply (W.callMessage κ q) = none
  list_admin : ∀ e, W.listProtocol.reply (W.adminAnswer e) = none
  list_offer : ∀ i e, W.listProtocol.reply (W.offerMessage i e) = none
  list_consent : ∀ i e, W.listProtocol.reply (W.consentMessage i e) = none
  list_moved : ∀ i e, W.listProtocol.reply (W.movedMessage i e) = none
  list_ok : ∀ m Ns, W.listProtocol.reply (W.okMsg m Ns) = none
  list_refusal : ∀ m, W.listProtocol.reply (W.refusalMsg m) = none
  list_members : ∀ κ L, W.listProtocol.reply (W.membersReplyMessage κ L) = none
  members_members : ∀ κ L, W.membersProtocol.reply (W.membersReplyMessage κ L) = some (κ, .ok L)
  members_reply : ∀ κ out, W.membersProtocol.reply (W.replyMessage κ out) = none
  members_call : ∀ κ q, W.membersProtocol.reply (W.callMessage κ q) = none
  members_admin : ∀ e, W.membersProtocol.reply (W.adminAnswer e) = none
  members_offer : ∀ i e, W.membersProtocol.reply (W.offerMessage i e) = none
  members_consent : ∀ i e, W.membersProtocol.reply (W.consentMessage i e) = none
  members_moved : ∀ i e, W.membersProtocol.reply (W.movedMessage i e) = none
  members_ok : ∀ m Ns, W.membersProtocol.reply (W.okMsg m Ns) = none
  members_refusal : ∀ m, W.membersProtocol.reply (W.refusalMsg m) = none
  members_list : ∀ κ L, W.membersProtocol.reply (W.listReplyMessage κ L) = none

/-- The listing of a state is sound and complete for its table and descriptions. -/
theorem listing_sound_complete {d : C} {x : StandardRegistryState N E Msg Key Dsc} (hx : W.decode d = some x)
    (φ : N → Option Dsc → Bool) :
    W.describing.Sound φ (listing φ x) d ∧ W.describing.Complete φ (listing φ x) d := by
  have hent : ∀ n, W.describing.entry d n = entryOf n x.table := fun n => entry_of hx n
  have hdesc : ∀ n, W.describing.description d n = findKey n x.descriptions := fun n => by
    simp only [describing, hx, Option.bind_some]
  refine ⟨fun n δ hm => ?_, fun n ⟨g, hg⟩ hsel => ?_⟩
  · obtain ⟨hm, hφ⟩ := List.mem_filter.1 hm
    obtain ⟨t, ht, he⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨by rw [hent]; exact entryOf_some_of_mem (n := t.1) (p := t.2) ht, by rw [hdesc], ?_⟩
    exact hφ
  · rw [hent] at hg
    rw [hdesc] at hsel
    refine List.mem_map.2 ⟨(n, findKey n x.descriptions), List.mem_filter.2 ⟨List.mem_map.2 ⟨(n, g), entryOf_mem hg, rfl⟩, hsel⟩, rfl⟩

section Contract

variable (hget : ∀ x, W.decode (W.enc x) = some x) (hM : W.Messages) (hR : W.Replies) {d0 : MessageMultiset Msg}
  {x00 : StandardRegistryState N E Msg Key Dsc} (h0 : W.decode d0 = some x00) (hinit : (W.program I τ).Init x00)
  {h : List (CommittedExecution E (MessageMultiset Msg))} (hl : Linked (some d0) h)
  (hB : ∀ c ∈ h, W.registryProgram I τ c.view c.steps)
include hget hM hR h0 hinit hl hB

/-- Discovery by descriptions and listing the listing contract for the witness: every listing it answers is
    for a `list(φ)` read through the same end and accepted, and is sound and complete over the table and
    descriptions at the end of the replying commit. -/
theorem listing_contract : W.describing.ListingContract W.listProtocol W.listAccepts h := by
  intro cb mo κ r hwo hr
  rcases mo with ⟨⟨k, j⟩, μm, cp⟩
  have hwo' := hwo
  obtain ⟨dd, v, hs, -⟩ := hwo
  cases hk : h[k]? with
  | none => simp [stepAt, hk] at hs
  | some cm =>
  obtain ⟨x0, hx0, hI, ⟨hne, -⟩ | ⟨wi, Λk, xk, o, x', Λ', F, T, hw, hv', hx', -⟩⟩ := commit_cases hget hM h0 hinit hl hB hk
  · simp [stepAt, hk, hne] at hs
  obtain ⟨-, d1, -, hmem⟩ := write_occurrence hk F hw T hwo' rfl
  obtain ⟨μ, hv, hcase⟩ := transition_write T hmem
  have hμ : μm = μ := count_single_pos (by rw [← hv, count_single_self]; exact Nat.one_pos)
  change (W.describing.listingProtocol W.listProtocol).reply μm = _ at hr
  rw [hμ] at hr
  have none_of : W.listProtocol.reply μ = none → False := fun h' => by
    simp only [Describing.listingProtocol, h'] at hr; cases hr
  rcases hcase with ⟨_, _, _, _, _, _, -, -, -, rfl, -, -⟩ | ⟨_, _, _, -, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩ |
    ⟨_, _, _, _, -, -, -, -, -, -, rfl, -⟩ | ⟨_, _, _, _, -, -, -, rfl, -⟩ | ⟨_, _, _, -, -, -, -, rfl⟩ |
    ⟨_, _, _, _, -, -, -, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, -, -, -, -, -, -, -, rfl, -⟩ | ⟨_, _, -, -, -, -, rfl⟩ |
    ⟨_, _, -, -, -, rfl, -⟩ | hsv
  · exact (none_of (hR.list_reply _ _)).elim
  · exact (none_of (hR.list_reply _ _)).elim
  · exact (none_of (hR.list_reply _ _)).elim
  · exact (none_of (hR.list_call _ _)).elim
  · exact (none_of (hR.list_reply _ _)).elim
  · exact (none_of (hR.list_reply _ _)).elim
  · exact (none_of (hR.list_reply _ _)).elim
  · exact (none_of (hR.list_admin _)).elim
  · exact (none_of (hR.list_offer _ _)).elim
  · exact (none_of (hR.list_consent _ _)).elim
  · exact (none_of (hR.list_moved _ _)).elim
  rcases hsv with ⟨_, _, _, -, -, -, -, -, -, rfl⟩ | ⟨_, _, -, -, rfl⟩ | ⟨_, _, _, _, _, -, -, -, rfl, -, -⟩ | ⟨_, rfl⟩ |
    ⟨κ0, φ, hp, hx'', rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, rfl, -⟩
  · exact (none_of (hR.list_ok _ _)).elim
  · exact (none_of (hR.list_ok _ _)).elim
  · exact (none_of (hR.list_ok _ _)).elim
  · exact (none_of (hR.list_refusal _)).elim
  · simp only [Describing.listingProtocol, hR.list_list] at hr
    simp only [describing, Option.isSome_some, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
      Call.Outcome.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨i, p, μr, Λr, r1, -, -, hvr, -, hs'⟩ := pending_read hk F hw hI.pending hp
    obtain ⟨rfl, hc, hacc⟩ := slotFill_list hs'
    have hfin : W.decode Λ'.data = some { xk with pending := none, reads := 0 } := by rw [← hx'']; exact hx'
    obtain ⟨hsd, hcp⟩ := listing_sound_complete hfin φ
    exact ⟨⟨(k, i), μr, 0⟩, φ, r1, hc, Nat.le_refl _, ⟨Λr, hvr, hacc⟩, cm, rfl, φ, _, Λ', rfl, rfl, hv', hsd, hcp⟩
  · exact (none_of (hR.list_members _ _)).elim
  · exact (none_of (hR.list_ok _ _)).elim

/-- The standard registry `members` for the witness: every member listing it answers is written in a commit
    whose view has the service end as an admin end, and lists exactly the member records of that view. -/
theorem members_listed : W.registry.MembersListed W.membersProtocol h := by
  intro cb mo κ r hwo hr
  rcases mo with ⟨⟨k, j⟩, μm, cp⟩
  have hwo' := hwo
  obtain ⟨dd, v, hs, -⟩ := hwo
  cases hk : h[k]? with
  | none => simp [stepAt, hk] at hs
  | some cm =>
  obtain ⟨x0, hx0, hI, ⟨hne, -⟩ | ⟨wi, Λk, xk, o, x', Λ', F, T, hw, hv', hx', -⟩⟩ := commit_cases hget hM h0 hinit hl hB hk
  · simp [stepAt, hk, hne] at hs
  obtain ⟨-, d1, -, hmem⟩ := write_occurrence hk F hw T hwo' rfl
  obtain ⟨μ, hv, hcase⟩ := transition_write T hmem
  have hμ : μm = μ := count_single_pos (by rw [← hv, count_single_self]; exact Nat.one_pos)
  change W.membersProtocol.reply μm = _ at hr
  rw [hμ] at hr
  have none_of : W.membersProtocol.reply μ = none → False := fun h' => by rw [h'] at hr; cases hr
  rcases hcase with ⟨_, _, _, _, _, _, -, -, -, rfl, -, -⟩ | ⟨_, _, _, -, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩ |
    ⟨_, _, _, _, -, -, -, -, -, -, rfl, -⟩ | ⟨_, _, _, _, -, -, -, rfl, -⟩ | ⟨_, _, _, -, -, -, -, rfl⟩ |
    ⟨_, _, _, _, -, -, -, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, -, -, -, -, -, -, -, rfl, -⟩ | ⟨_, _, -, -, -, -, rfl⟩ |
    ⟨_, _, -, -, -, rfl, -⟩ | hsv
  · exact (none_of (hR.members_reply _ _)).elim
  · exact (none_of (hR.members_reply _ _)).elim
  · exact (none_of (hR.members_reply _ _)).elim
  · exact (none_of (hR.members_call _ _)).elim
  · exact (none_of (hR.members_reply _ _)).elim
  · exact (none_of (hR.members_reply _ _)).elim
  · exact (none_of (hR.members_reply _ _)).elim
  · exact (none_of (hR.members_admin _)).elim
  · exact (none_of (hR.members_offer _ _)).elim
  · exact (none_of (hR.members_consent _ _)).elim
  · exact (none_of (hR.members_moved _ _)).elim
  rcases hsv with ⟨_, _, _, -, -, -, -, -, -, rfl⟩ | ⟨_, _, -, -, rfl⟩ | ⟨_, _, _, _, _, -, -, -, rfl, -, -⟩ | ⟨_, rfl⟩ |
    ⟨_, _, -, -, rfl⟩ | ⟨κ0, hp, hx'', rfl⟩ | ⟨_, rfl, -⟩
  · exact (none_of (hR.members_ok _ _)).elim
  · exact (none_of (hR.members_ok _ _)).elim
  · exact (none_of (hR.members_ok _ _)).elim
  · exact (none_of (hR.members_refusal _)).elim
  · exact (none_of (hR.members_list _ _)).elim
  · rw [hR.members_members] at hr
    simp only [Option.some.injEq, Prod.mk.injEq, Call.Outcome.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨i, p, μr, Λr, r1, -, -, hvr, -, hs'⟩ := pending_read hk F hw hI.pending hp
    obtain ⟨rfl, hc, had⟩ := slotFill_members hs'
    refine ⟨⟨(k, i), μr, 0⟩, (), r1, hc, Nat.le_refl _, ⟨Λr, hvr, trivial⟩, cm, rfl, (admin_iff hx0 _).2 had,
      fun e => ?_⟩
    rw [members_iff hx0, F.members]
  · exact (none_of (hR.members_ok _ _)).elim

end Contract

end StandardRegistryWitness

end Witness

end Entelia.SEL
