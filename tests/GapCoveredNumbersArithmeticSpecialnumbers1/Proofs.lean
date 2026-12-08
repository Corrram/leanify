import GapCoveredNumbersArithmeticSpecialnumbers1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoveredNumbersArithmeticSpecialnumbers1.Proofs
open GapCoveredNumbersArithmeticSpecialnumbers1

theorem proof0 : obligation0 := ⟨by unfold meaningful0; (intros; simp_all), by
  unfold claim0; (intros; solve_by_elim)⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; (intros; simp_all; linarith), by
  unfold claim1; (intros; solve_by_elim)⟩
theorem proof2 : obligation2 := ⟨by unfold meaningful2; (intros; aesop), by
  unfold claim2; (intros; solve_by_elim)⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; assumption⟩

end GapCoveredNumbersArithmeticSpecialnumbers1.Proofs
