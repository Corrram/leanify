import GapUnblockJB1335.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1335.Proofs
open GapUnblockJB1335 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ z
  let _ := z.dom
  let _ := z.fi
  have h := ((Ideal.smithNormalForm z.b z.N z.hn).bN z.i).property
  exact Eq.mp (congrArg (fun r : R => r ∈ z.N) ((Ideal.smithNormalForm z.b z.N z.hn).snf z.i)) h⟩

end GapUnblockJB1335.Proofs
