import GapCatU1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatU1.Proofs
open GapCatU1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ D _ F X; exact F.map_id X⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ D _ F X Y Z f g; exact F.map_comp f g⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; infer_instance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; infer_instance⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ D _ F ⟨h⟩; exact h.full⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; have := h.1; have := h.2; infer_instance⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; infer_instance⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; infer_instance⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i h; exact CategoryTheory.Functor.mono_of_mono_map _ h⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h; exact CategoryTheory.Functor.epi_of_epi_map _ h⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; infer_instance⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; exact CategoryTheory.Functor.final_comp _ _⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; exact CategoryTheory.Functor.initial_comp _ _⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; infer_instance⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; infer_instance⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; infer_instance⟩

theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intros; infer_instance⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intros; infer_instance⟩

end GapCatU1.Proofs
