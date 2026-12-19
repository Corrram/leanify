import GapUnblockJB419.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB419.Proofs
open GapUnblockJB419 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  exact congrArg (fun x => (⟨p.1,p.2.1,x⟩ : JBVJoinOf K)) ((LinearMap.ofIsComplProdEquiv p.1.2.2.property).symm_apply_apply p.2.2)⟩

end GapUnblockJB419.Proofs
