import GapUnblockJB113.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB113.Proofs
open GapUnblockJB113 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X _ _ Y _ _ f ⟨g, rfl⟩
  exact g.monotone⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X _ Y _ f ⟨g, rfl⟩
  exact g.continuous⟩

end GapUnblockJB113.Proofs
