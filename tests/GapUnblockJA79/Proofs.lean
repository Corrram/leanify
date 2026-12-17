import GapUnblockJA79.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA79.Proofs
open GapUnblockJA79 Leanify.Types

theorem data_eq {R : Type} [CommRing R] {A : ℝ → Set R} (D E : JFNatGradingData A) : D = E := by
  obtain ⟨F, hF, gF⟩ := D; obtain ⟨G, hG, gG⟩ := E
  obtain rfl : F = G := funext fun n => SetLike.coe_injective ((hF n).trans (hG n).symm)
  obtain rfl : gF = gG := by
    cases gF; cases gG; congr; exact Subsingleton.elim _ _
  rfl
theorem hull_eq {R : Type} [CommRing R] {A : ℝ → Set R} (D : JFNatGradingData A) (I : Ideal R) :
    JAGradedHullOf (I : Set R) A = ((I.homogeneousHull D.fam).toIdeal : Set R) := by
  have h : Nonempty (JFNatGradingData A) ∧ ∃ J : Ideal R, (J : Set R) = I := ⟨⟨D⟩, I, rfl⟩
  refine (dite_eq_left h).trans ?_
  have key : ∀ (E : JFNatGradingData A) (J : Ideal R), (J : Set R) = I → ((J.homogeneousHull E.fam).toIdeal : Set R) = (I.homogeneousHull D.fam).toIdeal := by
    intro E J hJ; obtain rfl := SetLike.coe_injective hJ; rw [data_eq E D]
  exact key _ _ h.2.choose_spec

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro R _ A h I _ _; exact ⟨h, I, rfl⟩, by
  unfold claim0; rintro R _ A ⟨D⟩ I H hH t ht; refine (hH t).2 ?_; change t ∈ JAGradedHullOf _ _; rw [hull_eq D]; exact Ideal.le_toIdeal_homogeneousHull _ _ ht⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro R _ A h I _ _; exact ⟨h, I, rfl⟩, by
  unfold claim1; rintro R _ A ⟨D⟩ I H hH; exact ⟨D, (I.homogeneousHull D.fam).toIdeal, ((Set.ext hH).trans (hull_eq D I)).symm, (I.homogeneousHull D.fam).isHomogeneous⟩⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro R _ A h I _ _; exact ⟨h, I, rfl⟩, by
  unfold claim2; rintro R _ A ⟨D⟩ I H hH J hJ ⟨E, J', hJ', hh⟩ t ht
  obtain rfl := SetLike.coe_injective hJ'
  have ht : t ∈ JAGradedHullOf _ _ := (hH t).1 ht
  rw [hull_eq E] at ht; rw [← hh.toIdeal_homogeneousHull_eq_self]; exact Ideal.homogeneousHull_mono _ hJ ht⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro _ rfl
  intro R S T _ _ _ _ _ f g hf _ x
  have h : IsIntegral R ((AlgHom.equalizer f g).val x) := hf _
  exact (isIntegral_algHom_iff (AlgHom.equalizer f g).val Subtype.val_injective).1 h⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro _ rfl; exact RingHom.Flat.ofLocalizationPrime⟩

end GapUnblockJA79.Proofs
