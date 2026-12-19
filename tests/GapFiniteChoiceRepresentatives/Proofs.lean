import GapFiniteChoiceRepresentatives.Article

namespace GapFiniteChoiceRepresentatives.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨l,o⟩
  exact List.foldl_argAux_eq_none (· < ·)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro p
  exact PrimeMultiset.card_ofPrime p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro t
  exact ⟨Ordnode.toBinaryTree_toOrdNode t, Ordnode.size_toOrdNode t⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨s,x,h⟩
  exact h.equivQuotient_index_apply x⟩

end GapFiniteChoiceRepresentatives.Proofs
