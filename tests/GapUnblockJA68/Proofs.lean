import GapUnblockJA68.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA68.Proofs
open GapUnblockJA68 Leanify.Types

open Affine
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem simplex_of {S : Set V} (hf : S.Finite) (ha : AffineIndependent ℝ ((↑) : S → V)) {n : ℕ} (hc : S.ncard = n + 1) :
    ∃ s : Simplex ℝ V n, Set.range s.points = S := by
  have := hf.to_subtype
  let e : Fin (n + 1) ≃ S := (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq]; exact hc)).symm
  exact ⟨⟨(↑) ∘ e, ha.comp_embedding e.toEmbedding⟩, by simp [Set.range_comp]⟩
theorem simplex {S : Set V} (h : S.Finite ∧ (∃ z, z ∈ S) ∧ AffineIndependent ℝ ((↑) : S → V)) : ∃ (n : ℕ) (s : Simplex ℝ V n), Set.range s.points = S := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ((Set.ncard_pos h.1).2 h.2.1).ne'
  exact ⟨n, simplex_of h.1 h.2.2 hn⟩
theorem simplexOne {S : Set V} (h : S.Finite ∧ AffineIndependent ℝ ((↑) : S → V)) (h2 : ∃ z, ∃ s ∈ S, z ∈ S ∧ ¬s = z) :
    ∃ (n : ℕ) (s : Simplex ℝ V (n + 1)), Set.range s.points = S := by
  obtain ⟨z, s, hs, hz, hn⟩ := h2
  have := (Set.one_lt_ncard_iff h.1).2 ⟨s, z, hs, hz, hn⟩
  exact ⟨S.ncard - 2, simplex_of h.1 h.2 (by omega)⟩
theorem triangle {S : Set V} (h : AffineIndependent ℝ ((↑) : S → V))
    (h3 : ∃ a b, ∃ p ∈ S, b ∈ S ∧ a ∈ S ∧ ¬p = b ∧ ¬p = a ∧ ¬b = a ∧ ∀ q ∈ S, q = p ∨ q = b ∨ q = a) :
    ∃ s : Simplex ℝ V (0 + 2), Set.range s.points = S := by
  obtain ⟨a, b, p, hp, hb, ha, h1, h2, h3, h4⟩ := h3
  have e : S = {p, b, a} := Set.ext fun q => ⟨fun hq => by simpa using h4 q hq, by rintro (rfl | rfl | rfl) <;> assumption⟩
  have hc : S.ncard = 3 := by rw [e]; exact Set.ncard_eq_three.2 ⟨p, b, a, h1, h2, h3, rfl⟩
  exact simplex_of (by rw [e]; simp) h hc
theorem same {n m : ℕ} (s : Simplex ℝ V n) (t : Simplex ℝ V m) (h : Set.range s.points = Set.range t.points) :
    ∃ e : Fin (n + 1) ≃ Fin (m + 1), t = s.reindex e := by
  let e := (Equiv.ofInjective _ s.independent.injective).trans ((Set.equivOfEq h).trans (Equiv.ofInjective _ t.independent.injective).symm)
  refine ⟨e, Simplex.ext fun i => ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  have : t.points (e j) = s.points j := by
    have := Equiv.apply_ofInjective_symm t.independent.injective (Set.equivOfEq h (Equiv.ofInjective _ s.independent.injective j))
    exact this
  simp [this, Simplex.reindex]
theorem same' {n m : ℕ} (s : Simplex ℝ V n) (i : Fin (n + 1)) (t : Simplex ℝ V m) (j : Fin (m + 1)) (h : Set.range s.points = Set.range t.points)
    (hj : t.points j = s.points i) : ∃ e : Fin (n + 1) ≃ Fin (m + 1), t = s.reindex e ∧ j = e i := by
  obtain ⟨e, rfl⟩ := same s t h
  exact ⟨e, rfl, (Equiv.symm_apply_eq e).1 (s.independent.injective hj)⟩
theorem circumcenterE {n : ℕ} (s : Simplex ℝ V n) : JASimplexCircumcenterOf (Set.range s.points) = s.circumcenter := by
  have h : JASimplexOf (Set.range s.points) := ⟨_, s, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he⟩ := same s h.choose_spec.choose h.choose_spec.choose_spec.symm
  rw [he]; exact s.circumcenter_reindex e
theorem circumradiusE {n : ℕ} (s : Simplex ℝ V n) : JASimplexCircumradiusOf (Set.range s.points) = s.circumradius := by
  have h : JASimplexOf (Set.range s.points) := ⟨_, s, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he⟩ := same s h.choose_spec.choose h.choose_spec.choose_spec.symm
  rw [he]; exact s.circumradius_reindex e
theorem centroidE {n : ℕ} (s : Simplex ℝ V n) : JASimplexCentroidOf (Set.range s.points) = s.centroid := by
  have h : JASimplexOf (Set.range s.points) := ⟨_, s, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he⟩ := same s h.choose_spec.choose h.choose_spec.choose_spec.symm
  rw [he]; exact s.centroid_reindex e
theorem closedInteriorE {n : ℕ} (s : Simplex ℝ V n) : JASimplexHullOf (Set.range s.points) = s.closedInterior := by
  have h : JASimplexOf (Set.range s.points) := ⟨_, s, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he⟩ := same s h.choose_spec.choose h.choose_spec.choose_spec.symm
  rw [he]; exact s.closedInterior_reindex e
theorem interiorE {n : ℕ} (s : Simplex ℝ V (n + 1)) : JASimplexInteriorOf (Set.range s.points) = s.interior := by
  have h : JASimplexOneOf (Set.range s.points) := ⟨_, s, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he⟩ := same s h.choose_spec.choose h.choose_spec.choose_spec.symm
  rw [he]; exact s.interior_reindex e
theorem incenterE {n : ℕ} (s : Simplex ℝ V (n + 1)) : JASimplexIncenterOf (Set.range s.points) = s.incenter := by
  have h : JASimplexOneOf (Set.range s.points) := ⟨_, s, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he⟩ := same s h.choose_spec.choose h.choose_spec.choose_spec.symm
  rw [he]; exact s.incenter_reindex e
theorem inradiusE {n : ℕ} (s : Simplex ℝ V (n + 1)) : JASimplexInradiusOf (Set.range s.points) = s.inradius := by
  have h : JASimplexOneOf (Set.range s.points) := ⟨_, s, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he⟩ := same s h.choose_spec.choose h.choose_spec.choose_spec.symm
  rw [he]; exact s.inradius_reindex e
theorem mongePointE {n : ℕ} (s : Simplex ℝ V (n + 2)) : JASimplexMongeOf (Set.range s.points) = s.mongePoint := by
  have h : JASimplexTwoOf (Set.range s.points) := ⟨_, s, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he⟩ := same s h.choose_spec.choose h.choose_spec.choose_spec.symm
  rw [he]; exact s.mongePoint_reindex e
theorem ninePointCircleE {n : ℕ} (s : Simplex ℝ V (n + 1)) : JASimplexNineCenterOf (Set.range s.points) = s.ninePointCircle.center := by
  have h : JASimplexOneOf (Set.range s.points) := ⟨_, s, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he⟩ := same s h.choose_spec.choose h.choose_spec.choose_spec.symm
  rw [he]; rw [s.ninePointCircle_reindex e]
theorem ninePointRadiusE {n : ℕ} (s : Simplex ℝ V (n + 1)) : JASimplexNineRadiusOf (Set.range s.points) = s.ninePointCircle.radius := by
  have h : JASimplexOneOf (Set.range s.points) := ⟨_, s, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he⟩ := same s h.choose_spec.choose h.choose_spec.choose_spec.symm
  rw [he]; rw [s.ninePointCircle_reindex e]
theorem altitudeE {n : ℕ} (s : Simplex ℝ V n) (i : Fin (n + 1)) : JASimplexAltitudeOf (s.points i) (Set.range s.points) = s.altitude i := by
  have h : JASimplexVertexOf (s.points i) (Set.range s.points) := ⟨_, s, i, rfl, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he, hi⟩ := same' s i h.choose_spec.choose h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.1.symm h.choose_spec.choose_spec.choose_spec.2
  rw [hi, he]; rw [s.altitude_reindex e]; simp
theorem altitudeFootE {n : ℕ} (s : Simplex ℝ V (n + 1)) (i : Fin (n + 1 + 1)) : JASimplexAltitudeFootOf (s.points i) (Set.range s.points) = s.altitudeFoot i := by
  have h : JASimplexVertexOneOf (s.points i) (Set.range s.points) := ⟨_, s, i, rfl, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he, hi⟩ := same' s i h.choose_spec.choose h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.1.symm h.choose_spec.choose_spec.choose_spec.2
  rw [hi, he]; rw [s.altitudeFoot_reindex e]; simp
theorem excenterE {n : ℕ} (s : Simplex ℝ V (n + 2)) (i : Fin (n + 2 + 1)) : JASimplexExcenterOf (s.points i) (Set.range s.points) = s.excenter {i} := by
  have h : JASimplexVertexTwoOf (s.points i) (Set.range s.points) := ⟨_, s, i, rfl, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he, hi⟩ := same' s i h.choose_spec.choose h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.1.symm h.choose_spec.choose_spec.choose_spec.2
  rw [hi, he]; rw [s.excenter_reindex e]; simp
theorem exradiusE {n : ℕ} (s : Simplex ℝ V (n + 2)) (i : Fin (n + 2 + 1)) : JASimplexExradiusOf (s.points i) (Set.range s.points) = s.exradius {i} := by
  have h : JASimplexVertexTwoOf (s.points i) (Set.range s.points) := ⟨_, s, i, rfl, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he, hi⟩ := same' s i h.choose_spec.choose h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.1.symm h.choose_spec.choose_spec.choose_spec.2
  rw [hi, he]; rw [s.exradius_reindex e]; simp
theorem touchpointE {n : ℕ} (s : Simplex ℝ V (n + 1)) (i : Fin (n + 1 + 1)) : JASimplexTouchOf (s.points i) (Set.range s.points) = s.touchpoint ∅ i := by
  have h : JASimplexVertexOneOf (s.points i) (Set.range s.points) := ⟨_, s, i, rfl, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he, hi⟩ := same' s i h.choose_spec.choose h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.1.symm h.choose_spec.choose_spec.choose_spec.2
  rw [hi, he]; rw [s.touchpoint_reindex e]; simp
theorem signedInfDistE {n : ℕ} (x : V) (s : Simplex ℝ V (n + 1)) (i : Fin (n + 1 + 1)) : JASimplexSignedOf x (s.points i) (Set.range s.points) = s.signedInfDist i x := by
  have h : JASimplexVertexOneOf (s.points i) (Set.range s.points) := ⟨_, s, i, rfl, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he, hi⟩ := same' s i h.choose_spec.choose h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.1.symm h.choose_spec.choose_spec.choose_spec.2
  rw [hi, he]; rw [s.signedInfDist_reindex e]; simp
end
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem medianE {n : ℕ} (s : Simplex ℝ V (n + 1)) (i : Fin (n + 1 + 1)) : JASimplexMedianOf (s.points i) (Set.range s.points) = (s.median i : Set V) := by
  have h : JASimplexVertexOneOf (s.points i) (Set.range s.points) := ⟨_, s, i, rfl, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he, hi⟩ := same' s i h.choose_spec.choose h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.1.symm h.choose_spec.choose_spec.choose_spec.2
  rw [hi, he]; rw [Simplex.median_reindex]; simp
theorem medialE {n : ℕ} (s : Simplex ℝ V (n + 1)) : JASimplexMedialOf (Set.range s.points) = Set.range s.medial.points := by
  have h : JASimplexOneOf (Set.range s.points) := ⟨_, s, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨e, he⟩ := same s h.choose_spec.choose h.choose_spec.choose_spec.symm
  rw [he, Simplex.medial_reindex, Simplex.reindex_range_points]
/-- Two medians of a simplex with a third vertex meet in the centroid alone. -/
theorem two_medians {n : ℕ} (s : Simplex ℝ V (n + 1)) {i j k : Fin (n + 1 + 1)} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : V}
    (hi : x ∈ s.median i) (hj : x ∈ s.median j) : x = s.centroid := by
  rw [s.median_eq_line_point_centroid] at hi hj
  have hx : x = (x - s.centroid) +ᵥ s.centroid := by simp
  rw [hx] at hi hj
  obtain ⟨a, ha⟩ := vadd_right_mem_affineSpan_pair.1 hi
  obtain ⟨b, hb⟩ := vadd_right_mem_affineSpan_pair.1 hj
  have h := (affineIndependent_iff_linearIndependent_vsub ℝ _ k).1 (s.affineIndependent_points_update_centroid k)
  have h2 := linearIndependent_iff'.1 h {⟨i, hik⟩, ⟨j, hjk⟩} (fun t => if t.1 = i then a else -b) (by
    rw [Finset.sum_pair (by simpa using hij)]
    simp only [Function.update_self, Function.update_of_ne hik, Function.update_of_ne hjk, ite_eq_right hij.symm, ite_true]
    rw [ha, neg_smul, hb, add_neg_cancel]) ⟨i, hik⟩ (by simp)
  simp only [ite_true] at h2
  rw [h2, zero_smul] at ha
  exact sub_eq_zero.1 ha.symm
/-- The medial simplex has the centroid of the simplex. -/
theorem medial_centroid {n : ℕ} (s : Simplex ℝ V (n + 1)) : s.medial.centroid = s.centroid := by
  refine (Simplex.eq_centroid_iff_sum_vsub_eq_zero.2 ?_).symm
  simp only [Simplex.medial_points, Simplex.faceOppositeCentroid_vsub_centroid_eq_smul_vsub]
  rw [← Finset.smul_sum, ← neg_eq_zero, ← smul_neg, ← Finset.sum_neg_distrib]
  simp only [neg_vsub_eq_vsub_rev, Simplex.centroid_weighted_vsub_eq_zero, smul_zero]
end

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro V _ _ S h p hp q hq A
  obtain ⟨n, s, rfl⟩ := simplexOne h ⟨q, p, hp, hq⟩; obtain ⟨i, rfl⟩ := hp; exact ⟨fun _ => ⟨_, s, i, rfl, rfl⟩, fun _ => ⟨_, s, rfl⟩⟩, by
  unfold claim0; intro V _ _ S h p hp q hq A hA
  obtain ⟨n, s, rfl⟩ := simplexOne h ⟨q, p, hp, hq⟩; obtain ⟨i, rfl⟩ := hp
  refine (hA _).2 ?_; change JASimplexCentroidOf _ ∈ JASimplexMedianOf _ _; rw [centroidE, medianE]; exact s.centroid_mem_median i⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro V _ _ S h p hp q hq r hr x A
  obtain ⟨n, s, rfl⟩ := simplexOne h ⟨q, p, hp, hq⟩; obtain ⟨i, rfl⟩ := hp; obtain ⟨⟨j, rfl⟩, -⟩ := hq
  exact ⟨fun _ => ⟨_, s, i, rfl, rfl⟩, fun _ _ => ⟨fun _ => ⟨_, s, j, rfl, rfl⟩, fun _ _ => ⟨_, s, rfl⟩⟩⟩, by
  unfold claim1; intro V _ _ S h p hp q hq r hr x A hA B hB hx
  obtain ⟨n, s, rfl⟩ := simplexOne h ⟨q, p, hp, hq⟩; obtain ⟨i, rfl⟩ := hp
  obtain ⟨⟨j, rfl⟩, hj⟩ := hq; obtain ⟨⟨⟨k, rfl⟩, hk⟩, hl⟩ := hr
  have h1 : x ∈ JASimplexMedianOf (s.points i) (Set.range s.points) := (hA x).1 hx.1
  have h2 : x ∈ JASimplexMedianOf (s.points j) (Set.range s.points) := (hB x).1 hx.2
  rw [medianE] at h1 h2; refine Eq.trans ?_ (centroidE s).symm
  exact two_medians s (fun e => hj (by rw [e])) (fun e => hk (by rw [e])) (fun e => hl (by rw [e])) h1 h2⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro V _ _ S h p hp q hq M
  obtain ⟨n, s, rfl⟩ := simplexOne h ⟨q, p, hp, hq⟩; obtain ⟨i, rfl⟩ := hp
  refine ⟨fun _ => ⟨_, s, rfl⟩, fun hM => ⟨⟨_, s.medial, ?_⟩, ⟨_, s, rfl⟩⟩⟩
  exact (medialE s).symm.trans (Set.ext hM).symm, by
  unfold claim2; intro V _ _ S h p hp q hq M hM
  obtain ⟨n, s, rfl⟩ := simplexOne h ⟨q, p, hp, hq⟩; obtain ⟨i, rfl⟩ := hp
  obtain rfl : M = _ := (Set.ext hM).trans (medialE s)
  change JASimplexCentroidOf _ = JASimplexCentroidOf _; rw [centroidE, centroidE, medial_centroid]⟩

end GapUnblockJA68.Proofs
