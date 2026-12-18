import GapUnblockJB271.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB271.Proofs
open GapUnblockJB271 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ Y _ _ f
  exact f.toMulEquiv.bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ Y _ _ f
  exact f.toAddEquiv.bijective⟩

end GapUnblockJB271.Proofs
