import GapUnblockJB427.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB427.Proofs
open GapUnblockJB427 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ _ p
  let := p.finite
  intro j
  exact ⟨_,p.internal.subordinateOrthonormalBasis_subordinate rfl j p.orth⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ _ p
  simp only [DirectSum.IsInternal.subordinateOrthonormalBasis]⟩

end GapUnblockJB427.Proofs
