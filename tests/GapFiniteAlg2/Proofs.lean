import GapFiniteAlg2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFiniteAlg2.Proofs
open GapFiniteAlg2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; assumption⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; assumption⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; subst_vars; apply Rat.cast_nonneg.mpr; unfold Rel.edgeDensity; positivity⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; assumption⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; assumption⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rfl⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rfl⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rfl⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rfl⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; assumption⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; assumption⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rfl⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; rfl⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; rfl⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; assumption⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; assumption⟩

theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intros; assumption⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intros; assumption⟩

theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intros; assumption⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intros; assumption⟩

theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intros; assumption⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intros; assumption⟩

end GapFiniteAlg2.Proofs
