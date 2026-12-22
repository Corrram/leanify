import GapUnblockJB507.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB507.Proofs
open GapUnblockJB507 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  let _ := p.finite
  exact MeasureTheory.uniformIntegrable_finite p.hp p.fin p.lp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  let _ := p.finite
  exact MeasureTheory.unifTight_finite p.fin p.lp⟩

end GapUnblockJB507.Proofs
