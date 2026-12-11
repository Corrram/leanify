import GapOverTypes.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOverTypes.Proofs
open GapOverTypes Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact le_refl _⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact le_refl _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact le_refl _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; exact le_refl _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; subst_vars; exact grade_strictMono ‹_›⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; simp⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; simp⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rfl⟩

end GapOverTypes.Proofs
