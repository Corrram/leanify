import GapUnblockJB185.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB185.Proofs
open GapUnblockJB185 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact ⟨LinearMap.range_eq_top.mp p.range_leftDeriv, LinearMap.range_eq_top.mp p.range_rightDeriv⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f
  let := f.hp
  exact MeasureTheory.Lp.memLp _⟩

end GapUnblockJB185.Proofs
