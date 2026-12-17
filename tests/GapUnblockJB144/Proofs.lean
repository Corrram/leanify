import GapUnblockJB144.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB144.Proofs
open GapUnblockJB144 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ B
  exact fun _ h => B.zero' h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ f
  exact f.2.2.2.2.2.2.lipschitzWith.continuous⟩

end GapUnblockJB144.Proofs
