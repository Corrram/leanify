import GapUnblockJB260.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB260.Proofs
open GapUnblockJB260 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ Y _ _ f
  exact f.hasCompactSupport'⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ Y _ _ f
  exact f.map_zero'⟩

end GapUnblockJB260.Proofs
