import GapUnblockJB634.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB634.Proofs
open GapUnblockJB634 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro F _ z
  classical
  exact Projectivization.cross_orthogonal_left z.h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro F _ z
  classical
  exact Projectivization.cross_orthogonal_right z.h⟩

end GapUnblockJB634.Proofs
