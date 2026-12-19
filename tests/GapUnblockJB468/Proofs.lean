import GapUnblockJB468.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB468.Proofs
open GapUnblockJB468 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ p
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ p
  exact congrArg (fun x => (⟨p.1,p.2.1,x⟩ : JBPVectorTupleOf R)) ((LinearEquiv.piRing R p.2.1 (Fin p.1) R).apply_symm_apply p.2.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ p
  exact congrArg (fun x => (⟨p.1,p.2.1,x⟩ : JBPVectorMapOf R)) ((LinearEquiv.piRing R p.2.1 (Fin p.1) R).symm_apply_apply p.2.2)⟩

end GapUnblockJB468.Proofs
