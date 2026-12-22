import GapUnblockJB245.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB245.Proofs
open GapUnblockJB245 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ _ x
  let := x.ring
  let := x.dom
  let := x.alg
  let := x.tf
  exact congrArg (fun y => (⟨x.S,y⟩ : JBClosurePointOf R)) (neg_neg x.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ _ x
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero x.pos.out)⟩

end GapUnblockJB245.Proofs
