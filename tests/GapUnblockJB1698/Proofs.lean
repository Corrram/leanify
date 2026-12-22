import GapUnblockJB1698.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1698.Proofs
open GapUnblockJB1698 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.v (CategoryTheory.ConcreteCategory.congr_hom (AlgebraicTopology.AlternatingFaceMapComplex.ε_app_f_zero z.X) z.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact AlgebraicTopology.AlternatingFaceMapComplex.ε_app_f_zero _⟩

end GapUnblockJB1698.Proofs
