import GapCoveredTypes3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoveredTypes3.Proofs
open GapCoveredTypes3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; assumption⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; assumption⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; exact Iff.rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rfl⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; exact Iff.rfl⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; assumption⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; assumption⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; assumption⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ _ a b; exact Set.finite_Ico a b⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; assumption⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; assumption⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X _ _ b; exact Set.finite_Iic b⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ _ a b; exact Set.finite_Ioc a b⟩

end GapCoveredTypes3.Proofs
