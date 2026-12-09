import GapReopenedB3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReopenedB3.Proofs
open GapReopenedB3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; rw [Set.ext h]; exact Distribution.isClosed_dsupport⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact Iff.rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact Matrix.isDiag_diagonal _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; exact AnalyticOn.differentiableOn h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; subst_vars; rename_i h; exact le_sSup h⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; subst_vars; rename_i h; exact sInf_le h⟩

end GapReopenedB3.Proofs
