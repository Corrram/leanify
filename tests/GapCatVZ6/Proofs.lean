import GapCatVZ6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatVZ6.Proofs
open GapCatVZ6 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; intro X Y e _; show CategoryTheory.IsIso e.inv; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨h1, h2⟩ := h; exact CategoryTheory.MorphismProperty.isColocal_antitone (fun _ _ _ hf => h1 _ hf) _ h2⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; obtain ⟨h1, h2⟩ := h; exact CategoryTheory.MorphismProperty.isLocal_antitone (fun _ _ _ hf => h1 _ hf) _ h2⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rfl⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; constructor⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; assumption⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; infer_instance⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; infer_instance⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; infer_instance⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; infer_instance⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; infer_instance⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i h; exact h _⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rename_i h; exact h _⟩

end GapCatVZ6.Proofs
