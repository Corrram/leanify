import GapCatVZ10.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatVZ10.Proofs
open GapCatVZ10 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact CategoryTheory.Functor.map_id _ _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; exact CategoryTheory.NatTrans.naturality _ _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; exact CategoryTheory.NatTrans.comp_app _ _ _⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; simp⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; exact CategoryTheory.Functor.map_id _ _⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; exact CategoryTheory.Functor.map_id _ _⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; subst h; rfl⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i h; subst h; rfl⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i h; subst h; exact ⟨_, ⟨CategoryTheory.evaluationAdjunctionRight _ _⟩⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h; subst h; exact ⟨_, ⟨CategoryTheory.evaluationAdjunctionLeft _ _⟩⟩⟩

end GapCatVZ10.Proofs
