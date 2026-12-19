import GapUnblockJB2105.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2105.Proofs
open GapUnblockJB2105 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact z.f.supportLocallyFiniteWithinDomain' z.x (z.hu.symm ▸ z.d.subset z.h)⟩

end GapUnblockJB2105.Proofs
