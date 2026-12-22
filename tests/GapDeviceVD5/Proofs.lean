import GapDeviceVD5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVD5.Proofs
open GapDeviceVD5 Leanify.Types CategoryTheory

/- presheafid -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; assumption, by
  unfold claim0; intros; rename_i x _ h; subst h; exact (dite_eq_left rfl).trans ((congrArg (VDIn _) (by simp; rfl)).trans (VDIn_self x))⟩
/- truncgerel -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨c, c', e, rfl, rfl, rfl, h⟩ := h; exact ⟨c, c', e, rfl, rfl, rfl, h.toIsRelIff⟩⟩
/- trunclerel -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨c, c', e, rfl, rfl, rfl, h⟩ := h; exact ⟨c, c', e, rfl, rfl, rfl, h.toIsRelIff⟩⟩
/- shapeinjective -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; obtain ⟨c, c', e, rfl, rfl, rfl⟩ := h; exact e.injective_f⟩
/- lowerboundary -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h'; rintro ⟨c, c', e, rfl, rfl, rfl, h⟩; exact h.2 _ h'⟩
/- upperboundary -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h'; rintro ⟨c, c', e, rfl, rfl, rfl, h⟩; exact h.2 _ h'⟩

end GapDeviceVD5.Proofs
