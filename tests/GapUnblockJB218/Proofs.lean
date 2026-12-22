import GapUnblockJB218.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB218.Proofs
open GapUnblockJB218 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro t
  exact Nat.cast_nonneg t.2.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro t
  exact congrArg (fun x => (⟨t.1.1,t.2,x⟩ : JBApproxLevelOf)) (PFunctor.M.truncate_approx t.1.2 t.2)⟩

end GapUnblockJB218.Proofs
