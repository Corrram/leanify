import GapAlternatingComplexTerms.Article

namespace GapAlternatingComplexTerms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, A, f, t, ⟨h⟩, ⟨g⟩, c⟩
  classical
  intro d n p q r
  exact (HomologicalComplex.alternatingConstScIsoEven A h g d p q r).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, A, f, t, ⟨h⟩, ⟨g⟩, c⟩
  classical
  intro d n p q r
  exact (HomologicalComplex.alternatingConstScIsoOdd A h g d p q r).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, A, f, t, ⟨h⟩, ⟨g⟩, c⟩
  classical
  intro d n p q r
  exact (HomologicalComplex.alternatingConstHomologyIsoEven A h g d p q r).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, A, f, t, ⟨h⟩, ⟨g⟩, c⟩
  classical
  intro d n p q r
  exact (HomologicalComplex.alternatingConstHomologyIsoOdd A h g d p q r).hom_inv_id⟩

end GapAlternatingComplexTerms.Proofs
