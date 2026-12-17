import GapUnblockJA64.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA64.Proofs
open GapUnblockJA64 Leanify.Types

theorem data_eq {R : Type} [CommRing R] {A : ℝ → Set R} (D E : JFNatGradingData A) : D = E := by
  obtain ⟨F, hF, gF⟩ := D; obtain ⟨G, hG, gG⟩ := E
  obtain rfl : F = G := funext fun n => SetLike.coe_injective ((hF n).trans (hG n).symm)
  obtain rfl : gF = gG := by
    cases gF; cases gG; congr; exact Subsingleton.elim _ _
  rfl

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro R _ A x n hn h; exact ⟨fun _ => hn, fun _ => h⟩, by
  unfold claim0; rintro R _ A x _ ⟨m, rfl⟩ h ⟨h1, hx⟩
  rw [dite_eq_left h]
  have hx : x ∈ h.some.fam m := by rw [← SetLike.mem_coe, h.some.fam_eq]; exact hx
  refine (HomogeneousIdeal.mem_irrelevant_iff _ _).2 ?_
  rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne _ hx]
  rintro rfl; norm_num at h1⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro R _ A h; exact h, by
  unfold claim1; intro R _ A h
  exact ⟨h.some, (HomogeneousIdeal.irrelevant h.some.fam).toIdeal, by rw [dite_eq_left h], (HomogeneousIdeal.irrelevant h.some.fam).isHomogeneous⟩⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro R _ A h I _ _; exact ⟨h, I, rfl⟩, by
  unfold claim2; intro R _ A h I J hJ a ha
  have h' : Nonempty (JFNatGradingData A) ∧ ∃ J : Ideal R, (J : Set R) = I := ⟨h, I, rfl⟩
  have e : h'.2.choose = I := SetLike.coe_injective h'.2.choose_spec
  have := (hJ a).1 ha; rw [dite_eq_left h', e] at this; exact Ideal.toIdeal_homogeneousCore_le _ _ this⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro R _ A h I _ _; exact ⟨h, I, rfl⟩, by
  unfold claim3; rintro R _ A h I ⟨D, J, hJ, hI⟩ t
  obtain rfl : J = I := SetLike.coe_injective hJ
  have h' : Nonempty (JFNatGradingData A) ∧ ∃ K : Ideal R, (K : Set R) = J := ⟨h, J, rfl⟩
  have e : h'.2.choose = J := SetLike.coe_injective h'.2.choose_spec
  rw [dite_eq_left h', e, data_eq h'.1.some D, hI.toIdeal_homogeneousCore_eq_self]; rfl⟩

end GapUnblockJA64.Proofs
