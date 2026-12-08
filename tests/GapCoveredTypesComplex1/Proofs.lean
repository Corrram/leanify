import GapCoveredTypesComplex1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoveredTypesComplex1.Proofs
open GapCoveredTypesComplex1 Leanify.Types

theorem proof0 : obligation0 := ⟨by trivial, by
  unfold claim0; (intros; tauto)⟩
theorem proof1 : obligation1 := ⟨by trivial, by
  unfold claim1; (intros; tauto)⟩
theorem proof2 : obligation2 := ⟨by trivial, by
  unfold claim2; (intros; tauto)⟩
theorem proof3 : obligation3 := ⟨by trivial, by
  unfold claim3; (intros; solve_by_elim)⟩
theorem proof4 : obligation4 := ⟨by constructor <;> simp_all, by
  unfold claim4; (intros; solve_by_elim)⟩

end GapCoveredTypesComplex1.Proofs
