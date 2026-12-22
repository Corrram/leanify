import GapUnblockJB295.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB295.Proofs
open GapUnblockJB295 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ p
  exact p.2.2.hom.hom.continuous⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro H s hs
  exact hs.preimage (JBTopStartOf (JBRestrictedHomotopyOf H)).2.2.hom'.continuous⟩

end GapUnblockJB295.Proofs
