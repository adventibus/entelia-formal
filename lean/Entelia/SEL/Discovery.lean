/-
  Entelia-SEL — Discovery: descriptions and listing (`spec/sel.md`: discovery by descriptions and listing)

  A describing registry has, besides its table `D : Name ⇀ Endpoint`, a description map
  `Δ : Name ⇀ Desc`, both read from its data. No invariant relates their domains: an entry
  with no description is listed with `⊥` (`none`), and `Δ` outside `dom D` is never read.

  Listing is a call (the call protocol): `call(κ, list(φ))` with a filter `φ` on `Name × Desc_⊥`, answered
  by `reply(κ, ok(L))` with `L` a finite list of pairs `(n, δ)`, `δ ∈ Desc_⊥`. The listing
  contract the listing contract is keyed grounding with `RS_list`: for the table `D'` and descriptions `Δ'` at
  the end of the replying commit, `L` is sound (every pair is an entry of `D'` with its
  description `Δ'_⊥(n)`, and matches `φ`) and complete over the table (every entry of `D'`
  matching `φ` is listed). Completeness is over the table, not over the described names, so a
  client concludes absence from the table itself.

  Discovery is not authorization: a listed name gives no endpoint; access is the lookup.
-/

import Entelia.SEL.Call

namespace Entelia.SEL

open Entelia.Foundation Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-- Discovery by descriptions and listing: a describing registry's listing interface: its table and
    descriptions read from data, the listing requests `list(φ)` with their filters, the filters' meaning on
    `Name × Desc_⊥`, and the listing results `L`. -/
structure Describing (E Msg Nm Dsc Flt Req Res : Type) where
  entry : MessageMultiset Msg → Nm → Option (Endpoint E)
  description : MessageMultiset Msg → Nm → Option Dsc
  listRequest : Req → Option Flt
  selects : Flt → Nm → Option Dsc → Prop
  listing : Res → Option (List (Nm × Option Dsc))

namespace Describing

variable {Nm Dsc Flt Req Res Key : Type} (D : Describing E Msg Nm Dsc Flt Req Res)

/-- Discovery by descriptions and listing the listing contract, soundness of `L` for filter `φ` against data
    `d`: every listed pair is an entry with its description and matches `φ`. -/
def Sound (φ : Flt) (L : List (Nm × Option Dsc)) (d : C) : Prop :=
  ∀ n δ, (n, δ) ∈ L → (∃ g, D.entry d n = some g) ∧ δ = D.description d n ∧ D.selects φ n δ

/-- Discovery by descriptions and listing the listing contract, completeness of `L` for filter `φ` against
    data `d`, over the table: every entry matching `φ` with its description `Δ_⊥(n)` is listed. -/
def Complete (φ : Flt) (L : List (Nm × Option Dsc)) (d : C) : Prop :=
  ∀ n, (∃ g, D.entry d n = some g) → D.selects φ n (D.description d n) → n ∈ L.map Prod.fst

/-- Completeness is over the table: against data with no entry, the empty listing is sound and
    complete for every filter (an undescribed entry would still have to be listed). -/
theorem empty_listing_of_no_entry (φ : Flt) (d : C) (hd : ∀ n, D.entry d n = none) :
    D.Sound φ [] d ∧ D.Complete φ [] d := by
  refine ⟨fun n δ h => by simp at h, fun n ⟨g, hg⟩ _ => ?_⟩
  rw [hd n] at hg
  exact absurd hg (by simp)

/-- Discovery by descriptions and listing `RS_list(κ, q, r, cm)`: `q` is a listing request `list(φ)`, `r` a
    listing `L`, and `L` is sound and complete for the table and descriptions at the end of `cm`. -/
def ListingResult : Call.ResultRelation E Msg Key Req Res :=
  fun _ q r cm => ∃ φ L Λ', D.listRequest q = some φ ∧ D.listing r = some L ∧
    commitFinalView cm = some Λ' ∧ D.Sound φ L Λ'.data ∧ D.Complete φ L Λ'.data

/-- Discovery by descriptions and listing: the listing class of the call protocol: calls as in `P`; a reply
    belongs to it when it is an ok-reply whose result is a listing. The listing contract applies to this
    class only, so a registry that also answers other calls through the same ends is not asked to make those
    answers listings. -/
def listingProtocol (P : Call.Protocol Msg Key Req Res) : Call.Protocol Msg Key Req Res where
  call := P.call
  reply μ := match P.reply μ with
    | some (κ, .ok r) => if (D.listing r).isSome then some (κ, .ok r) else none
    | _ => none

/-- Discovery by descriptions and listing the listing contract: keyed grounding of every service end,
    for the listing class, with `RS_list` and the registry's listing acceptance. -/
def ListingContract (P : Call.Protocol Msg Key Req Res) (Acc : Call.AcceptancePolicy E Msg Req)
    (h : List (CommittedExecution E C)) : Prop :=
  ∀ cb, KeyedGrounded (D.listingProtocol P) cb Acc (D.ListingResult (Key := Key)) h

/-- Discovery by descriptions and listing, one table: the describing registry's table is the registry's
    table `entry` (for example a Core registry role's), so listing speaks of the table lookups bind from. A
    condition where the two roles are combined in one program (the Session); Core's registry
    is unchanged. -/
def TableAgrees (entry : C → Nm → Option (Endpoint E)) : Prop := ∀ d n, D.entry d n = entry d n

end Describing

end Entelia.SEL
