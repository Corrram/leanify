import GapStructuralRest2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapStructuralRest2.Proofs
open GapStructuralRest2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; assumption⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; exact h.1.mono h.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i hp q; rw [hp]; rfl⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; exact Continuous.continuousGeneratedBy h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; exact @ContinuousEval.toContinuousEvalConst _ _ _ _ _ _ _ h⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; assumption⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i ha; subst_vars; rw [ha]; simp only [FiberBundle.extend_apply_self]; exact (famEquivOf _ _).symm_apply_apply _⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; subst_vars; exact congrArg Sigma.fst ((famEquivOf _ _).apply_symm_apply _)⟩

end GapStructuralRest2.Proofs
