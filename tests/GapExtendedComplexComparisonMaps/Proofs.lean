import GapExtendedComplexComparisonMaps.Article

namespace GapExtendedComplexComparisonMaps.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,I,J,s,t,e,K⟩
  exact (K.extendOpIso e).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,I,J,s,t,e,i⟩
  exact (e.extendFunctorCompEvalIso C (i := i) rfl).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,I,s,K,i⟩
  exact (HomologicalComplex.extend.XOpIso K i).hom_inv_id⟩

end GapExtendedComplexComparisonMaps.Proofs
