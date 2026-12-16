import GapUnblockJA36.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA36.Proofs
open GapUnblockJA36 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro K _ y hy z s t a; exact ⟨fun b hb => ⟨hb, hb, hb⟩, fun _ => hy⟩, by
  unfold claim0; rintro K _ _ ⟨n, rfl⟩ c u q f hu rfl h
  refine ⟨⟨n, rfl⟩, ?_⟩
  have e : (fun m : ℕ => u m) = fun m => q ^ m := funext fun m => by simpa using hu m ⟨m, rfl⟩
  rw [e]; exact (LinearRecurrence.geom_sol_iff_root_charPoly _ _).2 h⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro K _ y hy z s t; exact ⟨fun a ha _ => ⟨ha, ha⟩, fun _ _ a ha => ⟨ha, ha⟩⟩, by
  unfold claim1; rintro K _ _ ⟨n, rfl⟩ c u v h ⟨⟨-, hu⟩, -, hv⟩ _ ⟨k, rfl⟩
  have e := LinearRecurrence.eq_mk_of_is_sol_of_eq_init _ (init := fun i => u (i : ℕ)) hv (fun i => (h i ⟨i, rfl⟩ (by have := i.2; simp only [Nat.floor_natCast] at this; exact_mod_cast this)).symm) k
  exact (LinearRecurrence.eq_mk_of_is_sol_of_eq_init _ (init := fun i => u (i : ℕ)) hu (fun _ => rfl) k).trans e.symm⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; assumption, by
  unfold claim2; rintro K _ _ ⟨n, rfl⟩ c a u rfl; refine ⟨⟨n, rfl⟩, ?_⟩; simpa using LinearRecurrence.is_sol_mkSol _ _⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; exact ⟨⟨2, by norm_num⟩, ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩, by
  unfold claim3; rintro K _ c u ⟨-, h⟩
  have key : ∀ k : ℕ, k = 2 → LinearRecurrence.IsSolution (⟨k, fun i => c (i : ℕ)⟩ : LinearRecurrence K) (fun m => u (m : ℝ)) → u 2 = c 0 * u 0 + c 1 * u 1 := by
    rintro _ rfl h; have := h 0; simpa [Fin.sum_univ_two] using this
  exact key _ (Nat.floor_ofNat 2) h⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro _ - _ - _ - _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ⟨D, X, Y, h, rfl, rfl, rfl, hf⟩ ⟨e, ha⟩
  exact_mod_cast hf.x_le_x (a := Pell.Solution₁.mk a b (by exact_mod_cast e)) (by exact_mod_cast ha)⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro _ - _ - _ - _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ⟨D, X, Y, h, rfl, rfl, rfl, hf⟩ ⟨⟨e, ha⟩, hb⟩
  exact_mod_cast hf.y_le_y (a := Pell.Solution₁.mk a b (by exact_mod_cast e)) (by exact_mod_cast ha) (by exact_mod_cast hb)⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro _ - _ - _ - ⟨D, X, Y, h, rfl, rfl, rfl, hf⟩; exact_mod_cast hf.d_pos⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro _ - _ - ⟨D, X, Y, h, hD, rfl, rfl, hf⟩
  obtain rfl : D = 2 := by exact_mod_cast hD
  have h1 : 1 < X := hf.1
  have h3 : X ≤ 3 := hf.x_le_x (a := Pell.Solution₁.mk 3 2 (by norm_num)) (by show (1 : ℤ) < 3; norm_num)
  have h2 : X ≠ 2 := by rintro rfl; omega
  have : X = 3 := by omega
  exact_mod_cast this⟩

end GapUnblockJA36.Proofs
