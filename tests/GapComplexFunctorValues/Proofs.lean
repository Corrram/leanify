import GapComplexFunctorValues.Article

namespace GapComplexFunctorValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, X, i⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, X, i⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, X, i⟩
  exact ⟨rfl, (HomologicalComplex.natIsoSc' V c (c.prev i) i (c.next i) rfl rfl).hom_inv_id⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, I, c, X, i⟩
  exact (HomologicalComplex.homologyFunctorIso' V c (c.prev i) i (c.next i) rfl rfl).hom_inv_id⟩

end GapComplexFunctorValues.Proofs
