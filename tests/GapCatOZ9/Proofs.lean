import GapCatOZ9.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatOZ9.Proofs
open GapCatOZ9 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; casesm* _ ∧ _; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; casesm* _ ∧ _; infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; casesm* _ ∧ _; exact (CategoryTheory.Limits.biprod.mapIso (CategoryTheory.asIso _) (CategoryTheory.asIso _)).isIso_hom⟩
end GapCatOZ9.Proofs
