import GapRetractIdempotence.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRetractIdempotence.Proofs
open GapRetractIdempotence Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  change (S.r ≫ S.i) ≫ (S.r ≫ S.i) = S.r ≫ S.i
  rw [Category.assoc, ← Category.assoc S.i, S.h, Category.id_comp]⟩

end GapRetractIdempotence.Proofs
