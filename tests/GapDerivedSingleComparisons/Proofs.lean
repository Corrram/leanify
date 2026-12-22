import GapDerivedSingleComparisons.Article

namespace GapDerivedSingleComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,d⟩
  exact (DerivedCategory.singleFunctorsPostcompQIso C).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,d⟩
  exact (DerivedCategory.singleFunctorsPostcompQhIso C).inv_hom_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,d,n⟩
  exact (DerivedCategory.singleFunctorIsoCompQh C n).hom_inv_id⟩

end GapDerivedSingleComparisons.Proofs
