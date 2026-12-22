import GapBundledArrowEncodings.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBundledArrowEncodings.Proofs
open GapBundledArrowEncodings Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  exact (CategoryTheory.Arrow.equivSigma C).left_inv A⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c T
  exact (CategoryTheory.Arrow.equivSigma C).right_inv T⟩

end GapBundledArrowEncodings.Proofs
