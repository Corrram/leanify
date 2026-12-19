import GapUnblockJB423.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB423.Proofs
open GapUnblockJB423 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  exact Subalgebra.mulMap'_surjective p.2.1 p.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  exact congrArg (fun x => (⟨p.1,p.2.1,x⟩ : JBVAlgPointOf K)) (p.2.1.lTensorBot.apply_symm_apply p.2.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ p
  exact congrArg (fun x => (⟨p.1,p.2.1,x⟩ : JBVAlgPointOf K)) (p.2.1.rTensorBot.apply_symm_apply p.2.2)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro K _ p
  rfl⟩

end GapUnblockJB423.Proofs
