import GapMonoidCoefficientEmbeddings.Article

namespace GapMonoidCoefficientEmbeddings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X R _ x
  exact Finsupp.single_eq_same⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X R _ x
  exact Finsupp.single_eq_same⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X R _ x
  exact Finsupp.single_eq_same⟩

end GapMonoidCoefficientEmbeddings.Proofs
