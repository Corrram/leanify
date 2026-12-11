import GapCoveredNumbersArithmeticCongruences1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoveredNumbersArithmeticCongruences1.Proofs
open GapCoveredNumbersArithmeticCongruences1

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; assumption⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro m _ n _; exact abs_sub_comm m n⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; (intros; simp_all), by
  unfold claim2; (intros; solve_by_elim)⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; linarith⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; linarith⟩

theorem proof5 : obligation5 := ⟨by unfold meaningful5; (intros; simp_all), by
  unfold claim5; (intros; tauto)⟩
theorem proof6 : obligation6 := ⟨by unfold meaningful6; (intros; simp_all), by
  unfold claim6; (intros; solve_by_elim)⟩
theorem proof7 : obligation7 := ⟨by unfold meaningful7; (intros; simp_all), by
  unfold claim7; (intros; solve_by_elim)⟩
theorem proof8 : obligation8 := ⟨by unfold meaningful8; (intros; aesop), by
  unfold claim8; (intros; solve_by_elim)⟩

end GapCoveredNumbersArithmeticCongruences1.Proofs
