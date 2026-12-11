import GapRelFam1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRelFam1.Proofs
open GapRelFam1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X Y R x h; exact h x⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X Y R y h; exact h y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X Y R h; exact h.1⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X Y R a b y h; exact h.1 h.2.1 h.2.2⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X Y R x a b h; exact h.1 h.2.1 h.2.2⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X Y R h; exact h.1⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X Y R A B hB a ha y hy; exact ((hB y).mp hy) ha⟩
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
  unfold claim14; intro X f g x h; exact h x⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; exact Equiv.Perm.SameCycle.refl _ _⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; exact Equiv.Perm.Disjoint.symm ‹_›⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; assumption⟩

theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intros; assumption⟩
end GapRelFam1.Proofs
