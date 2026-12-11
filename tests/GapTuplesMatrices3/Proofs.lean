import GapTuplesMatrices3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTuplesMatrices3.Proofs
open GapTuplesMatrices3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; subst_vars; exact Polynomial.mahlerMeasure_nonneg _⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; subst_vars; exact Polynomial.derivRootWeight_nonneg _ _ _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rfl⟩

end GapTuplesMatrices3.Proofs
