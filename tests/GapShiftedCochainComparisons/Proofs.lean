import GapShiftedCochainComparisons.Article

namespace GapShiftedCochainComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X, n, i⟩
  exact ((CochainComplex.shiftEval V n i (n + i) rfl).app X).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X, n, i⟩
  exact ((CochainComplex.shiftShortComplexFunctorIso V n i (n + i) rfl).app X).hom_inv_id⟩

end GapShiftedCochainComparisons.Proofs
