import GapUnblockJA61.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA61.Proofs
open GapUnblockJA61 Leanify.Types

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

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro V _ _ S h p hp q hq; exact simplexOne h ⟨q, p, hp, hq⟩, by
  unfold claim0; intro V _ _ S h p hp q hq
  obtain ⟨n, s, rfl⟩ := simplexOne h ⟨q, p, hp, hq⟩; obtain ⟨i, rfl⟩ := hp
  change 0 < JASimplexInradiusOf _; rw [inradiusE]; exact s.inradius_pos⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro V _ _ S h p hp q hq
  obtain ⟨n, s, rfl⟩ := simplexOne h ⟨q, p, hp, hq⟩; obtain ⟨i, rfl⟩ := hp; exact ⟨⟨_, s, rfl⟩, ⟨_, s, rfl⟩⟩, by
  unfold claim1; intro V _ _ S h p hp q hq
  obtain ⟨n, s, rfl⟩ := simplexOne h ⟨q, p, hp, hq⟩; obtain ⟨i, rfl⟩ := hp
  change JASimplexCentroidOf _ ∈ JASimplexInteriorOf _; rw [centroidE, interiorE, Simplex.centroid, Finset.centroid_def]
  refine (Simplex.affineCombination_mem_interior_iff (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)).2 fun i => ?_
  rw [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin]
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro V _ _ S h p hp q hq; exact ⟨simplexOne h ⟨q, p, hp, hq⟩, simplexOne h ⟨q, p, hp, hq⟩⟩, by
  unfold claim2; intro V _ _ S h p hp q hq
  obtain ⟨n, s, rfl⟩ := simplexOne h ⟨q, p, hp, hq⟩; obtain ⟨i, rfl⟩ := hp
  change JASimplexIncenterOf _ ∈ JASimplexInteriorOf _; rw [incenterE, interiorE]; exact s.incenter_mem_interior⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro V _ _ S h p hp q hq c
  obtain ⟨n, s, rfl⟩ := simplexOne h ⟨q, p, hp, hq⟩; obtain ⟨i, rfl⟩ := hp; exact ⟨⟨_, s, rfl⟩, fun _ => ⟨⟨_, s, i, rfl, rfl⟩, ⟨_, s, rfl⟩⟩⟩, by
  unfold claim3; intro V _ _ S h p hp q hq c hc
  obtain ⟨n, s, rfl⟩ := simplexOne h ⟨q, p, hp, hq⟩; obtain ⟨i, rfl⟩ := hp
  change JASimplexSignedOf _ _ _ = JASimplexInradiusOf _; rw [signedInfDistE, inradiusE, hc.trans (incenterE s)]; exact s.signedInfDist_incenter i⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro V _ _ S h p hp q hq c
  obtain ⟨n, s, rfl⟩ := simplexOne h ⟨q, p, hp, hq⟩; obtain ⟨i, rfl⟩ := hp; exact ⟨⟨_, s, rfl⟩, fun _ _ => ⟨⟨_, s, i, rfl, rfl⟩, fun _ => ⟨_, s, rfl⟩⟩⟩, by
  unfold claim4; intro V _ _ S h p hp q hq c hc t ht
  obtain ⟨n, s, rfl⟩ := simplexOne h ⟨q, p, hp, hq⟩; obtain ⟨i, rfl⟩ := hp
  change _ = JASimplexInradiusOf _; rw [inradiusE, hc.trans (incenterE s), ht.trans (touchpointE s i), ← dist_eq_norm, dist_comm]; exact s.dist_incenter i⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro V _ _ S h p hp q hq _
  obtain ⟨n, s, rfl⟩ := simplexOne h ⟨q, p, hp, hq⟩; obtain ⟨i, rfl⟩ := hp; exact ⟨_, s, i, rfl, rfl⟩, by
  unfold claim5; intro V _ _ S h p hp q hq z hz x hx y hy
  obtain ⟨n, s, rfl⟩ := simplexOne h ⟨q, p, hp, hq⟩; obtain ⟨i, rfl⟩ := hp
  obtain ⟨⟨j, rfl⟩, hj⟩ := hx; obtain ⟨⟨k, rfl⟩, hk⟩ := hy
  rw [hz.trans (altitudeFootE s i)]
  have m : ∀ l, ¬s.points l = s.points i → s.points l ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points) := fun l hl => by
    rw [Simplex.range_faceOpposite_points]; exact mem_affineSpan ℝ ⟨l, fun e => hl (by rw [e]), rfl⟩
  have := EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal (affineSpan ℝ (Set.range (s.faceOpposite i).points)) (s.points i)
  rw [real_inner_comm]; exact this _ (AffineSubspace.vsub_mem_direction (m j hj) (m k hk))⟩

end GapUnblockJA61.Proofs
