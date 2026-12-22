import GapNumberingPrefixes.Article

namespace GapNumberingPrefixes.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,f,s,t⟩
  intro hs ht
  exact ⟨Finset.card_le_card, hs.subset_of_card_le_card ht⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,f,s⟩
  simp [Numbering.prefixed]⟩

end GapNumberingPrefixes.Proofs
