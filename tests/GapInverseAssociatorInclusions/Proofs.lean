import GapInverseAssociatorInclusions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInverseAssociatorInclusions.Proofs
open GapInverseAssociatorInclusions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  simp [CategoryTheory.sum.inlCompInrCompInverseAssociator, CategoryTheory.sum.inrCompInrCompInverseAssociator]
  exact ⟨rfl, Category.id_comp _, Category.id_comp _⟩⟩

end GapInverseAssociatorInclusions.Proofs
