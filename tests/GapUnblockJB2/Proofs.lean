import GapUnblockJB2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2.Proofs
open GapUnblockJB2 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; exact fun x y hy z => ⟨by simpa using hy, fun _ _ _ => by simpa using hy⟩, by
  unfold claim0; intro a s _ u hu v hv; subst hu hv; rfl⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; exact fun x y hy => ⟨by simpa using hy, by simpa using hy⟩, by
  unfold claim1; intro a s _; rw [show ((-a : ℝ) : UnitAddCircle) = -(a : UnitAddCircle) from rfl, HurwitzZeta.hurwitzZetaEven_neg]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro x y hy; rw [Complex.ofReal_zero, Complex.ofReal_one] at hy; rw [Complex.ofReal_one]
  exact ⟨⟨fun h => hy.1 (by linear_combination -h), Or.inl fun h => hy.2 (by linear_combination -h)⟩, hy.1, Or.inl hy.2⟩, by
  unfold claim2; intro a s _; rw [Complex.ofReal_one, HurwitzZeta.completedHurwitzZetaEven_one_sub]⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro a s; rw [Complex.ofReal_one, HurwitzZeta.completedHurwitzZetaOdd_one_sub]⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; exact fun x => ⟨Or.inl (by simp), by norm_num⟩, by
  unfold claim4; intro a; rw [Complex.ofReal_zero, HurwitzZeta.cosZeta_apply_zero]; push_cast; ring⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; exact fun x y hy z => ⟨Or.inl (by simpa using hy), fun _ _ _ _ => Or.inl (by simpa using hy)⟩, by
  unfold claim5; intro a s _ c hc d hd e he; subst hc hd he; rfl⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro A _ _ _ f ⟨φ, hφ, rfl⟩
  have h := map_one (⟨φ, hφ⟩ : WeakDual.characterSpace ℂ A)
  rw [Complex.ofReal_one]; exact h⟩

end GapUnblockJB2.Proofs
