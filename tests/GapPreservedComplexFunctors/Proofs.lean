import GapPreservedComplexFunctors.Article

namespace GapPreservedComplexFunctors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, W, w, b, F, ⟨z⟩, ⟨p⟩⟩
  exact (CategoryTheory.ShortComplex.cyclesFunctorIso F).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, W, w, b, F, ⟨z⟩, ⟨p⟩⟩
  exact (CategoryTheory.ShortComplex.opcyclesFunctorIso F).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, W, w, b, F, ⟨z⟩, ⟨p⟩⟩
  exact (CategoryTheory.ShortComplex.homologyFunctorIso F).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, W, w, b, F, ⟨z⟩, ⟨p⟩⟩
  exact (CategoryTheory.ShortComplex.leftHomologyFunctorIso F).hom_inv_id⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨V, v, a, W, w, b, F, ⟨z⟩, ⟨p⟩⟩
  exact (CategoryTheory.ShortComplex.rightHomologyFunctorIso F).hom_inv_id⟩

end GapPreservedComplexFunctors.Proofs
