import GapCochainFunctorCoherence.Article

namespace GapCochainFunctorCoherence.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X⟩
  intro n i j k
  exact ((CochainComplex.shiftShortComplexFunctor' V n i j k (n+i) (n+j) (n+k) rfl rfl rfl).app X).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X, n⟩
  intro F p
  exact ⟨((CategoryTheory.Functor.mapCochainComplexSingleFunctor F n).app X).hom_inv_id, rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, X⟩
  intro F G H p q r e
  exact ((CategoryTheory.Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).app X).hom_inv_id⟩

end GapCochainFunctorCoherence.Proofs
