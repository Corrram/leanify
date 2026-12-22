import GapUnblockJB498.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB498.Proofs
open GapUnblockJB498 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro A _ p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro A _ p
  let _ := p.pt
  exact NonUnitalStarAlgHom.continuous_realContinuousMapZeroOfNNReal p.φ p.h⟩

end GapUnblockJB498.Proofs
