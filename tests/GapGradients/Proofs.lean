import GapGradients.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGradients.Proofs
open GapGradients Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact HasGradientAt.gradient ‹_›⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; exact hasGradientWithinAt_iff_hasFDerivWithinAt.mpr (hasGradientAt_iff_hasFDerivAt.mp h).hasFDerivWithinAt⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rfl⟩
end GapGradients.Proofs
