import GapDeviceWZ6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceWZ6.Proofs
open GapDeviceWZ6 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i x h; obtain ⟨⟨φ, rfl, h⟩, h0⟩ := h; exact h _ h0⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i x y h; obtain ⟨φ, rfl, h⟩ := h; exact h⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; assumption, by
  unfold claim2; intros; rename_i h T hT; refine (hT 0).2 ?_; rw [dite_eq_left h]; exact Submodule.zero_mem _⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; assumption, by
  unfold claim3; intros; rename_i h B hB x; rw [hB, dite_eq_left h]; exact (QuadraticMap.associated_eq_self_apply ℝ _ x).trans (congrFun h.choose_spec x)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; exact h.1⟩
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; simp_all, by
  unfold claim5; intros; rfl⟩

end GapDeviceWZ6.Proofs
