import GapReopenedB4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReopenedB4.Proofs
open GapReopenedB4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; subst_vars; rename_i f s h; split_ifs with hk; exacts [absurd (show (0:ℝ) < (f.1 : ℝ) by exact_mod_cast hk) (not_lt.mpr h), by simp]⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; subst_vars; rename_i f s h; split_ifs with hk; exacts [absurd (show (0:ℝ) < (f.1 : ℝ) by exact_mod_cast hk) (not_lt.mpr h), by simp]⟩

end GapReopenedB4.Proofs
