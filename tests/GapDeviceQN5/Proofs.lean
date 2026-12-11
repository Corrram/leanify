import GapDeviceQN5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceQN5.Proofs
open GapDeviceQN5 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; apply ZZeroMem⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; apply ZZeroMem⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i x hx hP; obtain ⟨K, hKI, hK⟩ := hP; obtain rfl := SetLike.coe_injective hKI; obtain ⟨y, hy, e⟩ := @Ideal.exists_eq_mul_of_pure _ _ K hK _ hx; exact ⟨y, hy, e⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i g h; obtain ⟨⟨K, rfl, hK⟩, hgg⟩ := h; exact (hK (show g ^ 2 ∈ K by rw [pow_two]; exact hgg)).resolve_left (by norm_num)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i g h; obtain ⟨⟨K, rfl, hK⟩, hgg⟩ := h; exact (hK (show (2 : ℕ) • g ∈ K by rw [two_nsmul]; exact hgg)).resolve_left (by norm_num)⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i x hx hH; obtain ⟨K, hKI, hK⟩ := hH; obtain rfl := SetLike.coe_injective hKI; have h := Ideal.mem_jacobson_bot.1 (hK.jac hx) 1; rw [mul_one, add_comm] at h; exact isUnitIn_univ.mpr h⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i x hx hA; obtain ⟨K, rfl, hK⟩ := hA; exact hK x hx⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; assumption⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; assumption⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; assumption⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; assumption⟩

end GapDeviceQN5.Proofs
