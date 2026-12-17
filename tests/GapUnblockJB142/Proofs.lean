import GapUnblockJB142.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB142.Proofs
open GapUnblockJB142 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ D
  exact D.2.decDom.finite_X₀⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ g
  simpa using g.2.bound' 0⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ _ v
  exact fun y => (WeakBilin.eval_continuous v.1 y).continuousAt⟩

end GapUnblockJB142.Proofs
