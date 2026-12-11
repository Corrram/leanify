import GapCoveredTypes4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoveredTypes4.Proofs
open GapCoveredTypes4 Leanify.Types

theorem proof0 : obligation0 := ⟨by trivial, by
  unfold claim0; (intros; solve_by_elim)⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ a b; exact Set.finite_Ioo a b⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; assumption⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ _ b; exact Set.finite_Iio b⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ _ a; exact Set.finite_Ici a⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ _ a; exact Set.finite_Ioi a⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro L _ a b; exact Set.left_mem_uIcc⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; tauto⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; tauto⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro L _ a b; exact inf_comm a b⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; assumption⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; assumption⟩

theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rfl⟩
theorem proof14 : obligation14 := ⟨by trivial, by
  unfold claim14; (intros; solve_by_elim)⟩

end GapCoveredTypes4.Proofs
