import GapMonicPolynomialSentences.Article

namespace GapMonicPolynomialSentences.Proofs
open Leanify.Types FirstOrder.Language FirstOrder.Ring
local instance : CompatibleRing ℚ := compatibleRingOfRing ℚ

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,v⟩
  exact realize_termOfFreeCommRing _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro n
  exact FirstOrder.Field.realize_genericMonicPolyHasRoot n⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro n
  simp [Sentence.Realize, FirstOrder.Field.realize_eqZero]⟩

end GapMonicPolynomialSentences.Proofs
