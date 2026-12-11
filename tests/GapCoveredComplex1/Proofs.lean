import GapCoveredComplex1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoveredComplex1.Proofs
open GapCoveredComplex1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rfl⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; (intros; aesop), by
  unfold claim1; (intros; solve_by_elim)⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; assumption⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; assumption⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; assumption⟩

end GapCoveredComplex1.Proofs
