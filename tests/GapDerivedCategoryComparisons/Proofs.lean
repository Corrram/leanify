import GapDerivedCategoryComparisons.Article

namespace GapDerivedCategoryComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, d⟩
  exact (DerivedCategory.quotientCompQhIso V).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, d⟩
  exact (DerivedCategory.Plus.quotientCompQhIso V).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, d⟩
  intro X n
  exact ((DerivedCategory.homologyFunctorFactors V n).app X).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, d⟩
  intro X n
  exact ((DerivedCategory.singleFunctorCompHomologyFunctorIso V n).app X).hom_inv_id⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨V, v, a, d⟩
  intro X n
  exact ((HomotopyCategory.homologyFunctorFactors V (ComplexShape.up ℤ) n).app X).hom_inv_id⟩

end GapDerivedCategoryComparisons.Proofs
