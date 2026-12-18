import GapUnblockJB227.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB227.Proofs
open GapUnblockJB227 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ x
  let := x.add
  let := x.mod
  exact congrArg (fun y => (⟨x.I,x.M,y⟩ : JBSeparatedOf R)) (neg_neg x.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ x
  exact x.x.property⟩

end GapUnblockJB227.Proofs
