import GapUnblockJA78.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA78.Proofs
open GapUnblockJA78 Leanify.Types

open NumberField IsDedekindDomain
section
variable {K : Type} [Field K] [NumberField K]
/-- A prime ideal as a subset of the field. -/
def inField (v : HeightOneSpectrum (RingOfIntegers K)) : Set K := {x | ∃ y ∈ v.asIdeal, ((y : RingOfIntegers K) : K) = x}
omit [NumberField K] in
theorem mem_inField (v : HeightOneSpectrum (RingOfIntegers K)) (x : RingOfIntegers K) : (x : K) ∈ inField v ↔ x ∈ v.asIdeal :=
  ⟨fun ⟨_, hy, e⟩ => RingOfIntegers.ext e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
omit [NumberField K] in
theorem inField_inj {v w : HeightOneSpectrum (RingOfIntegers K)} (h : inField v = inField w) : v = w :=
  HeightOneSpectrum.ext (Ideal.ext fun x => by rw [← mem_inField, h, mem_inField])
theorem placeE (w : FinitePlace K) : JAFinitePlacePrimeOf (⇑w) = inField w.maximalIdeal := by
  have h : ∃ ψ : AbsoluteValue K ℝ, ⇑ψ = ⇑w ∧ IsFinitePlace ψ := ⟨w.1, rfl, w.2⟩
  refine (dite_eq_left h).trans ?_
  rw [show JAFinitePlaceOfFun h = w from DFunLike.coe_injective h.choose_spec.1]; rfl
theorem primeE (v : HeightOneSpectrum (RingOfIntegers K)) : JAFinitePlaceOfPrimeOf (inField v) = ⇑(FinitePlace.mk v) := by
  have h : ∃ w : HeightOneSpectrum (RingOfIntegers K), inField w = inField v := ⟨v, rfl⟩
  exact (dite_eq_left h).trans (congrArg (fun w => ⇑(FinitePlace.mk w)) (inField_inj h.choose_spec))
theorem absE (v : HeightOneSpectrum (RingOfIntegers K)) (x : K) : JANormalizedAbsOf x (inField v) = HeightOneSpectrum.adicAbv K v x := by
  have h : ∃ w : HeightOneSpectrum (RingOfIntegers K), inField w = inField v := ⟨v, rfl⟩
  exact (dite_eq_left h).trans (congrArg (fun w => HeightOneSpectrum.adicAbv K w x) (inField_inj h.choose_spec))
end

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro K _ _ v h _ _; exact h, by
  unfold claim0; rintro K _ _ _ ⟨ψ, rfl, hψ⟩ P hP O hO x hx
  obtain ⟨y, rfl⟩ : ∃ y : RingOfIntegers K, (y : K) = x := ⟨⟨x, (hO x).1 hx⟩, rfl⟩
  rw [(Set.ext hP).trans (placeE ⟨ψ, hψ⟩), mem_inField, ← FinitePlace.norm_lt_one_iff_mem K]
  exact iff_of_eq (congrArg (· < 1) (FinitePlace.norm_embedding_eq ⟨ψ, hψ⟩ (y : K)))⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; rintro K _ _ _ ⟨ψ, rfl, hψ⟩ P
  refine ⟨fun _ => ⟨ψ, rfl, hψ⟩, fun hP => ⟨_, ((Set.ext hP).trans (placeE ⟨ψ, hψ⟩)).symm⟩⟩, by
  unfold claim1; rintro K _ _ _ ⟨ψ, rfl, hψ⟩ P hP
  obtain rfl := (Set.ext hP).trans (placeE ⟨ψ, hψ⟩)
  exact (primeE _).trans (congrArg (fun w : FinitePlace K => ⇑w) (FinitePlace.mk_maximalIdeal ⟨ψ, hψ⟩))⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; rintro K _ _ _ ⟨p, rfl⟩ v
  refine ⟨fun _ => ⟨p, rfl⟩, fun hv _ => ⟨(FinitePlace.mk p).1, ?_, (FinitePlace.mk p).2⟩⟩
  exact ((funext hv).trans (primeE p)).symm, by
  unfold claim2; rintro K _ _ _ ⟨p, rfl⟩ v hv t
  obtain rfl := (funext hv).trans (primeE p)
  refine iff_of_eq (congrArg (t ∈ ·) ((placeE (FinitePlace.mk p)).trans ?_)); rw [FinitePlace.maximalIdeal_mk]; rfl⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro K _ _ P h _; exact ⟨fun _ => h, fun _ _ => h⟩, by
  unfold claim3; rintro K _ _ _ ⟨p, rfl⟩ v hv x
  obtain rfl := (funext hv).trans (primeE p)
  refine Eq.trans ?_ (absE p x).symm; rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro K _ _ v h w h' _; exact ⟨fun _ => h, fun _ _ => h'⟩, by
  unfold claim4; rintro K _ _ _ ⟨ψ, rfl, hψ⟩ _ ⟨φ, rfl, hφ⟩ P hP hQ
  have e := inField_inj (((Set.ext hP).trans (placeE ⟨ψ, hψ⟩)).symm.trans ((Set.ext hQ).trans (placeE ⟨φ, hφ⟩)))
  exact congrArg (fun w : FinitePlace K => ⇑w.1) ((FinitePlace.maximalIdeal_inj _ _).1 e)⟩

end GapUnblockJA78.Proofs
