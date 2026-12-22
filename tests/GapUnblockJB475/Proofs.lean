import GapUnblockJB475.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB475.Proofs
open GapUnblockJB475 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ p
  exact Finsupp.linearCombinationOn_range R p.s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ p
  exact congrArg (fun x => (⟨p.M,x⟩ : JBModuleEntryOf R)) (Span.finsupp_linearCombination_repr R p.x)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ p
  exact congrArg (fun x => (⟨p.M,x⟩ : JBModuleEntryOf R)) (LinearMap.congr_fun (Finsupp.linearCombination_comp_addSingleEquiv p.i p.c p.h p.v) p.w)⟩

end GapUnblockJB475.Proofs
