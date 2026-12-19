import GapUnblockJB417.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB417.Proofs
open GapUnblockJB417 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  exact congrArg (fun x => (⟨p.1,p.2.1,p.2.2.2.1,x⟩ : JBVMulSumOf K)) (Submodule.mulLeftMap_eq_mulRightMap p.2.2.2.1 p.2.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  exact congrArg (fun x => (⟨p.1,p.2.1,x⟩ : JBVSumAutoOf K)) (Finsupp.lcongr_symm p.2.2.1 p.2.2.2)⟩

end GapUnblockJB417.Proofs
