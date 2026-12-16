import GapUnblockJB11.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB11.Proofs
open GapUnblockJB11 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ c x r S hS; rw [hS]; exact Iff.rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ c d r hr t ht S hS T hT h
  refine ⟨⟨c, r⟩, ⟨d, t⟩, ⟨hr.le, (Set.ext hS).symm⟩, ⟨ht.le, (Set.ext hT).symm⟩, ?_⟩
  exact EuclideanGeometry.Sphere.isExtTangent_iff_dist_center.2 ⟨by rw [dist_eq_norm]; exact h, hr.le, ht.le⟩⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro V _ _ P _ _ S T ⟨s, t, hs, ht, h⟩; exact ⟨t, s, ht, hs, h.symm⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro E _ _ S T ⟨s, t, ⟨_, hs⟩, ⟨_, ht⟩, ⟨p, h⟩⟩ he
  have hp : p ∈ S ∩ T := ⟨hs ▸ h.mem_left, ht ▸ h.mem_right⟩
  rw [he] at hp; exact hp trivial⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; exact fun E _ _ y z s _ t ht _ _ => ht.1, by
  unfold claim4; intro E _ _ c r S hS p hp A hA
  have e : (((⟨c, 0⟩ : EuclideanGeometry.Sphere E).orthRadius p : AffineSubspace ℝ E) : Set E) = A := (Set.ext hA).symm
  refine ⟨⟨_, e⟩, ⟨c, r⟩, ⟨hp.2 ▸ norm_nonneg _, (Set.ext hS).symm⟩, _, ?_, e⟩
  refine (EuclideanGeometry.Sphere.mem_tangentSet_iff).2 ?_
  exact ⟨p, by rw [EuclideanGeometry.mem_sphere, dist_eq_norm]; exact hp.2, rfl⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro E _ _ S A ⟨_, s, ⟨_, hs⟩, K, hK, rfl⟩ he
  obtain ⟨p, hp⟩ := EuclideanGeometry.Sphere.isTangent_of_mem_tangentSet hK
  have h : p ∈ S ∩ (K : Set E) := ⟨hs ▸ hp.mem_sphere, hp.mem_space⟩
  rw [he] at h; exact h trivial⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro E _ _ S T A ⟨s, t, hs, ht, K, hK, e⟩; exact ⟨⟨K, e⟩, s, hs, K, hK.1.1, e⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro E _ _ S T A ⟨s, t, hs, ht, K, hK, e⟩; exact ⟨⟨K, e⟩, t, ht, K, hK.1.2, e⟩⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro E _ _ S T A ⟨s, t, hs, ht, K, ⟨hK, p, hp, hw⟩, e⟩
  exact ⟨t, s, ht, hs, K, ⟨⟨hK.2, hK.1⟩, p, hp, hw.symm⟩, e⟩⟩
theorem diam_iff {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p q x : E) :
    Dist.dist x (midpoint ℝ p q) = Dist.dist p q / 2 ↔ inner ℝ (x - p) (x - q) = 0 := by
  have h1 : x - midpoint ℝ p q = (2:ℝ)⁻¹ • ((x - p) + (x - q)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have h2 : p - q = (x - q) - (x - p) := by abel
  have a1 := norm_add_sq_real (x - p) (x - q)
  have a2 := norm_sub_sq_real (x - q) (x - p)
  rw [real_inner_comm] at a2
  rw [dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have n1 := norm_nonneg ((x - p) + (x - q))
  have n2 := norm_nonneg ((x - q) - (x - p))
  constructor
  · intro h
    have e : ‖(x - p) + (x - q)‖ = ‖(x - q) - (x - p)‖ := by linarith
    rw [e] at a1; linarith
  · intro h
    have e : ‖(x - p) + (x - q)‖ = ‖(x - q) - (x - p)‖ := (sq_eq_sq₀ n1 n2).1 (by rw [a1, a2, h]; ring)
    rw [e]; ring
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro E _ _ p q x S hS; rw [hS]
  exact diam_iff p q x⟩
theorem pole_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E) (r : ℝ) (p : E) (K : AffineSubspace ℝ E)
    (h1 : Nonempty K) (h2 : K.direction.HasOrthogonalProjection) (h : K = (⟨c, 0⟩ : EuclideanGeometry.Sphere E).orthRadius p) :
    (⟨c, r⟩ : EuclideanGeometry.Sphere E).pole K = EuclideanGeometry.inversion c r p := by
  subst h
  have h := EuclideanGeometry.Sphere.orthogonalProjection_orthRadius_center (⟨c, r⟩ : EuclideanGeometry.Sphere E) p
  rw [EuclideanGeometry.Sphere.pole]; congr 1
theorem proof10 : obligation10 := ⟨by
  unfold meaningful10; intro E _ _ c r hr p hp A; refine ⟨fun _ => hp, fun hA => ?_⟩
  have e : (((⟨c, 0⟩ : EuclideanGeometry.Sphere E).orthRadius p : AffineSubspace ℝ E) : Set E) = A := (Set.ext hA).symm
  refine ⟨⟨_, e, inferInstance, inferInstance⟩, fun h => ?_, hr⟩
  exact hp (EuclideanGeometry.Sphere.center_mem_orthRadius_iff.1 ((hA c).1 h)), by
  unfold claim10; intro E _ _ c r hr p hp A hA
  have e : (((⟨c, 0⟩ : EuclideanGeometry.Sphere E).orthRadius p : AffineSubspace ℝ E) : Set E) = A := (Set.ext hA).symm
  have h : ∃ K : AffineSubspace ℝ E, (K : Set E) = A ∧ Nonempty K ∧ K.direction.HasOrthogonalProjection := ⟨_, e, inferInstance, inferInstance⟩
  rw [dite_eq_left h]
  have hK : Classical.choose h = (⟨c, 0⟩ : EuclideanGeometry.Sphere E).orthRadius p :=
    SetLike.coe_injective ((Classical.choose_spec h).1.trans e.symm)
  exact pole_eq c r p _ _ _ hK⟩
theorem per_of {n : ℝ} (h : Leanify.Prelude.isInt n ∧ 0 < n) : ∃ m : ℕ, (m : ℝ) = n := by
  obtain ⟨⟨z, rfl⟩, h⟩ := h
  have hz : 0 < z := by exact_mod_cast h
  lift z to ℕ using hz.le
  exact ⟨z, by simp⟩
theorem proof11 : obligation11 := ⟨by
  unfold meaningful11; exact fun x hx _ => ⟨per_of hx, per_of hx⟩, by
  unfold claim11; intro k _ x; congr 1; rw [AddCircle.coe_add_period]⟩
theorem proof12 : obligation12 := ⟨by
  unfold meaningful12; exact fun _ _ => ⟨⟨1, by simp⟩, two_ne_zero⟩, by
  unfold claim12; intro x hx; rw [Nat.floor_one, periodizedBernoulli, AddCircle.liftIco_coe_apply ⟨hx.1.le, by simpa using hx.2⟩, bernoulliFun_one]⟩

end GapUnblockJB11.Proofs
