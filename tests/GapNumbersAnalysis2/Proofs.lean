import GapNumbersAnalysis2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapNumbersAnalysis2.Proofs
open GapNumbersAnalysis2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; subst_vars; exact BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius _ (by assumption)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rfl⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; subst_vars; exact Nat.cast_nonneg _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; subst_vars; exact Nat.cast_nonneg _⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; assumption⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rfl⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; subst_vars; exact Polynomial.evalEval_CC _ _ _⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; assumption⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rfl⟩

end GapNumbersAnalysis2.Proofs
