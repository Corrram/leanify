import GapDeviceVD4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVD4.Proofs
open GapDeviceVD4 Leanify.Types CategoryTheory

/- functorsection -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; rename_i h _; obtain ⟨u, hu, h⟩ := h; simp only [h]; exact VDIn_index _ _, by
  unfold claim0; intros; rename_i X Y f s h _; obtain ⟨u, hu, h⟩ := h; change VDTransportOf (s X) f = s Y; rw [h X, h Y]; exact (VDTransport_in (u X) f).trans (congrArg _ (hu f))⟩
/- eventualrange -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨y, _, rfl⟩ := h; exact VDIn_index _ _⟩
/- compatiblefamily -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨x, h, _⟩ := h; rw [h]; exact VDIn_index _ _⟩

end GapDeviceVD4.Proofs
