import GapUnblockJB416.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB416.Proofs
open GapUnblockJB416 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  exact congrArg (fun x => (⟨p.1,p.2.1,x⟩ : JBVFreeGeneratorsOf K)) ((Finsupp.lift p.2.1 K p.1).symm_apply_apply p.2.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  exact LinearMap.splittingOfFinsuppSurjective_splits p.2.2.val p.2.2.property⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ p
  exact LinearMap.splittingOfFinsuppSurjective_injective p.2.2.val p.2.2.property⟩

end GapUnblockJB416.Proofs
