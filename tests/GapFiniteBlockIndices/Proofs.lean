import GapFiniteBlockIndices.Article

namespace GapFiniteBlockIndices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact congrArg (fun y => (⟨x.1,x.2.1,y⟩ : FiniteBlockIndex)) ((finSigmaFinEquiv (n := x.2.1)).symm_apply_apply x.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ x
  exact congrArg Prod.fst ((finTwoArrowEquiv' M).apply_symm_apply (finTwoArrowEquiv' M x).swap)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ x
  have h := finTwoArrowEquiv'_sum_eq (d := finTwoArrowEquiv' M x)
  rw [Equiv.symm_apply_apply] at h
  exact (finTwoArrowEquiv'_sum_eq (d := (finTwoArrowEquiv' M x).swap)).trans ((add_comm _ _).trans h.symm)⟩

end GapFiniteBlockIndices.Proofs
