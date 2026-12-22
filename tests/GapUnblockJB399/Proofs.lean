import GapUnblockJB399.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB399.Proofs
open GapUnblockJB399 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ p
  exact ⟨(AugmentedSimplexCategory.equivAugmentedCosimplicialObject (C := C)).unitIso.app p⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ p
  infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ p
  infer_instance⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ p
  infer_instance⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ p
  infer_instance⟩

end GapUnblockJB399.Proofs
