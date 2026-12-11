import GapCatU3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatU3.Proofs
open GapCatU3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; simp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ D _ F G ⟨e⟩; exact ⟨e.symm⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ D _ F G ⟨a⟩; exact a.isLeftAdjoint⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ D _ F G ⟨a⟩; exact a.isRightAdjoint⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ D _ ⟨e⟩; exact ⟨e.symm⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ D _ F _; exact ⟨F.asEquivalence⟩⟩
end GapCatU3.Proofs
