import GapCoveredNumbersArithmetic1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoveredNumbersArithmetic1.Proofs
open GapCoveredNumbersArithmetic1

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; tauto⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; tauto⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; assumption⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩

theorem proof4 : obligation4 := ⟨by trivial, by
  unfold claim4; (intros; tauto)⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; assumption⟩

theorem proof6 : obligation6 := ⟨by unfold meaningful6; (intros; simp_all), by
  unfold claim6; (intros; solve_by_elim)⟩

end GapCoveredNumbersArithmetic1.Proofs
