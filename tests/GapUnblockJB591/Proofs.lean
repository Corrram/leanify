import GapUnblockJB591.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB591.Proofs
open GapUnblockJB591 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ p
  exact Matrix.toBilin'_single p.A p.i p.j⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ p
  exact LinearMap.BilinForm.toMatrix'_toBilin' p.A⟩

end GapUnblockJB591.Proofs
