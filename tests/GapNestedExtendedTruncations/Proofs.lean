import GapNestedExtendedTruncations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapNestedExtendedTruncations.Proofs
open GapNestedExtendedTruncations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c a z t S
  exact S.t.eTruncLTLTToLT_app S.a S.b S.X⟩

end GapNestedExtendedTruncations.Proofs
