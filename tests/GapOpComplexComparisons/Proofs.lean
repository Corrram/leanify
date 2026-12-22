import GapOpComplexComparisons.Article

namespace GapOpComplexComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, X⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, X⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, X⟩
  exact (HomologicalComplex.opEquivalence V c).functor_unitIso_comp (Opposite.op X)⟩

end GapOpComplexComparisons.Proofs
