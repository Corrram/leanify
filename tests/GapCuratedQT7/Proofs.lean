import GapCuratedQT7.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCuratedQT7.Proofs
open GapCuratedQT7 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h _ _ hx; obtain ⟨C, rfl⟩ := h; exact C.add_mem hx.1 hx.2⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨C, rfl, h⟩ := h; exact h⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h x hx; obtain ⟨C, rfl, h⟩ := h; by_contra h0; exact h x hx.1 h0 hx.2⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; obtain ⟨C, rfl, h⟩ := h; exact h⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; obtain ⟨C, rfl⟩ := h; exact ⟨C.toConvexCone, rfl, C.zero_mem⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; obtain ⟨N, rfl⟩ := h; exact ⟨PointedCone.ofSubmodule N, rfl⟩⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i hC _ hx; rw [hC]; exact ConvexCone.subset_hull hx⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i hC _ hx; rw [hC]; exact PointedCone.subset_hull hx⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h _ hx; obtain ⟨⟨K, rfl⟩, ⟨F, rfl⟩, h⟩ := h; rw [QTConeOf_coe, QTConeOf_coe] at h; exact h.le hx⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; intros; assumption, by
  unfold claim9; intros; rename_i h _ hL _ hx; obtain ⟨K, rfl⟩ := h; rw [hL, QTConeOf_coe] at hx; exact hx.1⟩
theorem proof10 : obligation10 := ⟨by
  unfold meaningful10; intros; rename_i h; exact ⟨⟨0, fun x y => by rw [h x y]; rfl⟩, fun _ _ => ⟨0, fun x y => by rw [h x y]; rfl⟩⟩, by
  unfold claim10; intros; exact ⟨_, rfl⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h; obtain ⟨_, C, h, _⟩ := h; exact ⟨C, h⟩⟩
theorem proof12 : obligation12 := ⟨by
  unfold meaningful12; intros; rename_i hC _ hD _ _; exact ⟨fun _ => ⟨hC, hD⟩, fun _ _ => ⟨hC, hD⟩⟩, by
  unfold claim12; intros; rename_i hC _ hD _ _ h t ht; obtain ⟨C, rfl⟩ := hC; obtain ⟨D, rfl⟩ := hD; have h1 := (h.1 t).1 ht; refine (h.2 t).2 ?_; simp only [QTConeOf_coe] at h1 ⊢; exact PointedCone.minTensorProduct_le_maxTensorProduct _ _ h1⟩
theorem proof13 : obligation13 := ⟨by
  unfold meaningful13; intros; assumption, by
  unfold claim13; intros; rename_i h e; obtain ⟨φ, rfl⟩ := h; rw [QTFunctionalOf_coe] at e; have h0 : φ = 0 := (LinearIsometryEquiv.map_eq_zero_iff _).1 e.symm; rw [h0, zero_apply]⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; rename_i hu h; obtain ⟨φ, rfl⟩ := h; rw [hu]; have h : QTIsFunctionalOf (⇑φ) := ⟨φ, rfl⟩; simp only [QTFunctionalOf_coe, h, ite_true]; rfl⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; rename_i hP h; rw [hP] at h; obtain ⟨φ, h, _⟩ := h; exact ⟨φ, h⟩⟩

end GapCuratedQT7.Proofs
