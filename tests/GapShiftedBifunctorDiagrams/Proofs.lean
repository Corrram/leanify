import GapShiftedBifunctorDiagrams.Article

namespace GapShiftedBifunctorDiagrams.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,F,⟨u⟩,⟨v⟩,K,L,n⟩
  exact (CochainComplex.mapBifunctorHomologicalComplexShift₁Iso K L F n).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,F,⟨u⟩,⟨v⟩,K,L,n⟩
  exact (CochainComplex.mapBifunctorHomologicalComplexShift₂Iso K L F n).hom_inv_id⟩

end GapShiftedBifunctorDiagrams.Proofs
