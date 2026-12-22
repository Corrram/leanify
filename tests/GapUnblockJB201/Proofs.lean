import GapUnblockJB201.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB201.Proofs
open GapUnblockJB201 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro x
  let := x.top
  exact fun i => (continuous_apply i).continuousAt⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro i
  exact fun j x => i.1.t_inv j i.2 x⟩

end GapUnblockJB201.Proofs
