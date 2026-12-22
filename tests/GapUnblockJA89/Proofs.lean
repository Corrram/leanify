import GapUnblockJA89.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA89.Proofs
open GapUnblockJA89 Leanify.Types

theorem cardDim {V I : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [JAOrientedSpaceOf V] [Finite I]
    (h : JARealDimensionOf (α := V) = cardOf (Set.univ : Set I)) : Nat.card I = Module.finrank ℝ V := by
  rw [cardOf, Set.ncard_univ] at h; exact (Nat.cast_injective h).symm
theorem prodNorm {V I : Type} [LinearOrder I] [Finite I] [NormedAddCommGroup V] {n : ℕ} [Fintype I] (e : Fin n ≃o I) (x : I → V) :
    ∏ i : Fin n, ‖(x ∘ e) i‖ = ∏ᶠ (i : I) (_ : i ∈ (Set.univ : Set I)), ‖x i‖ := by
  simp only [Set.mem_univ, finprod_true, finprod_eq_prod_of_fintype]
  exact Fintype.prod_equiv e.toEquiv _ _ fun _ => rfl

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro K _ _ _ I _ V _ _ _ _ s hs _
  exact ⟨⟨hs.mk' s, rfl⟩, inferInstance, inferInstance⟩, by
  unfold claim0; intro K _ _ _ I _ V _ _ _ _ f hf d hd hc
  let := Fintype.ofFinite I; let := Classical.decEq I
  have hd' : d = LinearMap.det (hf.mk' f) := hd.trans (XAt_coe (hf.mk' f) (fun ψ : V →ₗ[K] V => LinearMap.det ψ) 1)
  have hc' : Fintype.card I = Module.finrank K V := by
    have := hc; simp only [cardOf, dimOf, Set.ncard_univ, Nat.cast_inj] at this
    rw [← Nat.card_eq_fintype_card, this, Submodule.span_univ, finrank_top]
  rw [hd']
  constructor
  · rintro ⟨φ, e, h⟩
    rw [show hf.mk' f = (φ : V →ₗ[K] V) from LinearMap.ext fun v => (congrFun e v).symm]
    exact (Orientation.map_eq_iff_det_pos _ φ hc').1 h
  · intro h
    refine ⟨LinearMap.equivOfDetNeZero (hf.mk' f) h.ne', rfl, (Orientation.map_eq_iff_det_pos _ _ hc').2 ?_⟩
    exact h⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro K _ _ _ I _ V _ _ _ _ f g ⟨⟨φ, rfl, h⟩, ⟨ψ, rfl, h'⟩⟩
  refine ⟨φ.trans ψ, rfl, ?_⟩
  have e : ∀ o : Orientation K V I, Orientation.map I (φ.trans ψ) o = Orientation.map I ψ (Orientation.map I φ o) := fun o => by
    induction o using Module.Ray.ind with | h v hv => rfl
  rw [e, h, h']⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro w V _ _ _ I _ _ x h; exact ⟨cardDim h, fun _ => Set.finite_univ⟩, by
  unfold claim2; intro w V _ _ _ I _ _ x h hw
  have hc := cardDim h
  let := Fintype.ofFinite I
  have : Fact (Module.finrank ℝ V = Module.finrank ℝ V) := ⟨rfl⟩
  rw [dite_eq_left hc] at hw
  have hp := prodNorm (monoEquivOfFin I (Nat.card_eq_fintype_card.symm.trans hc)) x
  rw [hw]; exact (Orientation.abs_volumeForm_apply_le _ _).trans hp.le⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro w V _ _ _ I _ _ x h _; exact ⟨cardDim h, fun _ => Set.finite_univ⟩, by
  unfold claim3; intro w V _ _ _ I _ _ x h ho hw
  have hc := cardDim h
  let := Fintype.ofFinite I
  have : Fact (Module.finrank ℝ V = Module.finrank ℝ V) := ⟨rfl⟩
  rw [dite_eq_left hc] at hw
  have hp := prodNorm (monoEquivOfFin I (Nat.card_eq_fintype_card.symm.trans hc)) x
  rw [hw]
  exact (Orientation.abs_volumeForm_apply_of_pairwise_orthogonal _ fun i j hij => ho _ _ fun e => hij ((OrderIso.injective _) e)).trans hp⟩

end GapUnblockJA89.Proofs
