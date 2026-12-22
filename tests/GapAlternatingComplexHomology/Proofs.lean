import GapAlternatingComplexHomology.Article

namespace GapAlternatingComplexHomology.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,h,⟨z⟩,n,X,⟨d⟩,⟨w⟩⟩
  exact isZero_zero C⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,h,⟨z⟩,n,X,⟨d⟩⟩
  exact isZero_zero C⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,h,⟨z⟩,X⟩
  exact ((ChainComplex.alternatingConstHomologyDataZero X 0 rfl).left.homologyIso).hom_inv_id⟩

end GapAlternatingComplexHomology.Proofs
