import Mathlib.Algebra.ContinuedFractions.Computation.CorrectnessTerminating
import GapUnblockJA11.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA11.Proofs
open GapUnblockJA11 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; rintro K _ y _ ⟨n, rfl⟩ s t a; exact ⟨⟨n, rfl⟩, fun h => ⟨⟨n, rfl⟩, fun _ => ⟨⟨n, rfl⟩, fun _ => ⟨n, rfl, by simpa using h⟩⟩⟩⟩, by
  unfold claim0; rintro K _ g n - a b c h ⟨rfl, rfl, rfl⟩; rw [GenContFract.conv_eq_num_div_den, mul_div_cancel₀ _ h]⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; exact ⟨0, by simp⟩, by
  unfold claim1; intro K _ g; simp⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ K _ g ⟨⟨k, hk, ht⟩, hmn⟩
  obtain rfl : k = m := by exact_mod_cast hk
  exact ⟨n, rfl, GenContFract.terminated_stable (by exact_mod_cast hmn) ht⟩⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ K _ g
  refine ⟨⟨m, rfl⟩, ?_⟩
  rintro h ⟨⟨k, hk, ht⟩, hmn⟩
  obtain rfl : k = m := by exact_mod_cast hk
  have h' : g.dens k ≠ 0 := by simpa using h
  exact ⟨⟨n, rfl, by rw [GenContFract.dens_stable_of_terminated (by exact_mod_cast hmn) ht]; exact h'⟩, ⟨k, rfl, h'⟩⟩, by
  unfold claim3; rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ K _ g - ⟨⟨k, hk, ht⟩, hmn⟩
  obtain rfl : k = m := by exact_mod_cast hk
  simpa using GenContFract.convs_stable_of_terminated (by exact_mod_cast hmn) ht⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; rintro K _ _ _ _ y _ ⟨n, rfl⟩ s; exact ⟨⟨n, rfl⟩, fun h _ => ⟨n, rfl, by simpa using h⟩⟩, by
  unfold claim4; rintro K _ _ _ _ x _ ⟨n, rfl⟩ g - ⟨rfl, k, hk, ht⟩
  obtain rfl : k = n := by exact_mod_cast hk
  let _ := Archimedean.floorRing K
  simpa using (GenContFract.of_correctness_of_terminatedAt ht).symm⟩

end GapUnblockJA11.Proofs
