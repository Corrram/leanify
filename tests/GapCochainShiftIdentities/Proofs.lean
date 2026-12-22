import GapCochainShiftIdentities.Article

namespace GapCochainShiftIdentities.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X⟩
  exact ((CochainComplex.shiftFunctorZero' V 0 rfl).app X).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X⟩
  intro n i
  exact ((CochainComplex.shiftFunctorAdd' V n i (n + i) rfl).app X).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, X⟩
  intro n i
  exact ((CochainComplex.ShiftSequence.shiftIso V n i (n + i) rfl).app X).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, X⟩
  intro F h n
  exact ((CategoryTheory.Functor.mapCochainComplexShiftIso F n).app X).hom_inv_id⟩

end GapCochainShiftIdentities.Proofs
