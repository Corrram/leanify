import GapExtendedMorphismComparisons.Article

namespace GapExtendedMorphismComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,I,J,s,t,e,⟨q⟩,K,L,x⟩
  exact (e.homEquiv K L).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,I,J,s,t,e,⟨q⟩,K,L,f,⟨h⟩,i⟩
  exact (e.liftExtendfArrowIso f h (i := i) rfl).hom_inv_id⟩

end GapExtendedMorphismComparisons.Proofs
