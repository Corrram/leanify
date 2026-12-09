import GapDeviceZ13.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceZ13.Proofs
open GapDeviceZ13 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; subst_vars; exact (unitInterval.sigmoid _).2.1⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact Nat.cast_nonneg _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact Nat.cast_nonneg _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; apply ZOneMem⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; assumption⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; assumption⟩

end GapDeviceZ13.Proofs
