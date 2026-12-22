import GapCochainDegreeReversal.Article

namespace GapCochainDegreeReversal.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X⟩
  exact ((ChainComplex.cochainComplexEquivalence V).unitIso.app X).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X⟩
  exact ((CochainComplex.opEquivalence V).unitIso.app (Opposite.op X)).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, T, t, X, Y, i⟩
  exact ⟨rfl, rfl⟩⟩

end GapCochainDegreeReversal.Proofs
