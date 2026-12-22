import GapUnblockJB89.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB89.Proofs
open GapUnblockJB89 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X _ Y _ f ⟨g, rfl⟩
  exact g.monotone⟩

end GapUnblockJB89.Proofs
