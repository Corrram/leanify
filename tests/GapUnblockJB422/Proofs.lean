import GapUnblockJB422.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB422.Proofs
open GapUnblockJB422 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  exact Submodule.mulMap'_surjective p.2.1 p.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  exact congrArg (fun x => (⟨p.1,p.2.1,x⟩ : JBVSubPointOf K)) (p.2.1.lTensorOne.apply_symm_apply p.2.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ p
  exact congrArg (fun x => (⟨p.1,p.2.1,x⟩ : JBVSubPointOf K)) (p.2.1.rTensorOne.apply_symm_apply p.2.2)⟩

end GapUnblockJB422.Proofs
