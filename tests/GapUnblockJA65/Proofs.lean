import GapUnblockJA65.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA65.Proofs
open GapUnblockJA65 Leanify.Types

theorem data_eq {R : Type} [CommRing R] {A : ℝ → Set R} (D E : JFNatGradingData A) : D = E := by
  obtain ⟨F, hF, gF⟩ := D; obtain ⟨G, hG, gG⟩ := E
  obtain rfl : F = G := funext fun n => SetLike.coe_injective ((hF n).trans (hG n).symm)
  obtain rfl : gF = gG := by
    cases gF; cases gG; congr; exact Subsingleton.elim _ _
  rfl

/-- The homomorphism of graded rings of the definitions. -/
theorem graded {R S : Type} [CommRing R] [CommRing S] {A : ℝ → Set R} {B : ℝ → Set S} {f : R → S} (h : JAGradedMapOf A B f) (D : JFNatGradingData A)
    (E : JFNatGradingData B) : ∃ φ : GradedRingHom D.fam E.fam, ∀ x, φ x = f x := by
  obtain ⟨D', E', φ, rfl, hf⟩ := h; obtain rfl := data_eq D' D; obtain rfl := data_eq E' E
  exact ⟨⟨φ, fun {n x} hx => hf n x hx⟩, fun _ => rfl⟩

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro R _ S _ A - B - f J ⟨E, J, hJ, hI⟩ h
  obtain ⟨D, -⟩ := id h; obtain ⟨φ, hφ⟩ := graded h D E
  refine ⟨D, (HomogeneousIdeal.comap φ ⟨J, hI⟩).toIdeal, ?_, HomogeneousIdeal.isHomogeneous _⟩
  rw [← hJ]; ext x; change φ x ∈ J ↔ f x ∈ J; rw [hφ]⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro R _ S _ A - B - f I ⟨D, I', hI', hI⟩ h
  obtain rfl : I' = I := SetLike.coe_injective hI'
  obtain ⟨-, E, -⟩ := id h; obtain ⟨φ, hφ⟩ := graded h D E
  refine ⟨E, (HomogeneousIdeal.map φ ⟨I', hI⟩).toIdeal, ?_, HomogeneousIdeal.isHomogeneous _⟩
  have hf : ∃ ψ : R →+* S, ⇑ψ = f := by obtain ⟨_, _, ψ, e, _⟩ := h; exact ⟨ψ, e⟩
  rw [dite_eq_left hf]; change (Ideal.map φ I' : Set S) = _
  have e : (φ : R →+* S) = hf.choose := RingHom.ext fun x => (hφ x).trans (congrFun hf.choose_spec x).symm
  have e2 : ZSubOf (I' : Set R) (Ideal.span (I' : Set R)) = I' := ZSubOf_coe _ _
  rw [e2, ← e]; rfl⟩

end GapUnblockJA65.Proofs
