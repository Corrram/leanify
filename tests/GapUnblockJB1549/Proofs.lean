import GapUnblockJB1549.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1549.Proofs
open GapUnblockJB1549 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact (UniformSpaceCat.Hom.hom z.g).property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact (UniformSpaceCat.Hom.hom (CategoryTheory.CategoryStruct.comp z.f z.g)).property.continuous⟩

end GapUnblockJB1549.Proofs
