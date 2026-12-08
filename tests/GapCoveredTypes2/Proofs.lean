import GapCoveredTypes2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoveredTypes2.Proofs
open GapCoveredTypes2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; assumption⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ V _ _ A _ p; exact zero_vadd V p⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X op a b h; exact h a b⟩

theorem proof4 : obligation4 := ⟨by trivial, by
  unfold claim4; (intros; simp_all)⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; assumption⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; assumption⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; assumption⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; assumption⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; assumption⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; assumption⟩

theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; assumption⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; assumption⟩

end GapCoveredTypes2.Proofs
