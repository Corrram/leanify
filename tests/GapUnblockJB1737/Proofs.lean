import GapUnblockJB1737.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1737.Proofs
open GapUnblockJB1737 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact z.h.unique z.s.isIndex⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  have e := z.h.unique z.s.isIndex
  cases z with
  | mk m k n s j h =>
    dsimp at e
    subst j
    rfl⟩

end GapUnblockJB1737.Proofs
