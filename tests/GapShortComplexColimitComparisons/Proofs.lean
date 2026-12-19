import GapShortComplexColimitComparisons.Article

namespace GapShortComplexColimitComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, b, J, j, F⟩
  intro h
  exact (CategoryTheory.ShortComplex.isColimitColimitCocone F).desc_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, b, J, j, F⟩
  intro h
  exact (CategoryTheory.ShortComplex.isColimitOfIsColimitπ (CategoryTheory.ShortComplex.colimitCocone F) (CategoryTheory.ShortComplex.isColimitπ₁MapCoconeColimitCocone F) (CategoryTheory.ShortComplex.isColimitπ₂MapCoconeColimitCocone F) (CategoryTheory.ShortComplex.isColimitπ₃MapCoconeColimitCocone F)).desc_self⟩

end GapShortComplexColimitComparisons.Proofs
