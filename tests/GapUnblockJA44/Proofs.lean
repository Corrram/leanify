import GapUnblockJA44.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA44.Proofs
open GapUnblockJA44 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; subst_vars; simp [FreeNonUnitalNonAssocAlgebra.lift_of_apply]⟩

end GapUnblockJA44.Proofs
