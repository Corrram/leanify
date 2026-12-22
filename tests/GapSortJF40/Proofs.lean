import GapSortJF40.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF40.Proofs
open GapSortJF40 Leanify.Types CategoryTheory

/- product -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨rfl, rfl⟩ := h; exact mul_smul (α := WeierstrassCurve.VariableChange _) _ _ _⟩
/- inverse -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨rfl, rfl⟩ := h; exact (inv_smul_smul (G := WeierstrassCurve.VariableChange _) _ _).symm⟩
/- imageelliptic -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ W V C D E h; subst h; constructor
  · intro h; have := h
    have e : (C⁻¹ • (C • W) : WeierstrassCurve R) = W := inv_smul_smul (G := WeierstrassCurve.VariableChange R) C W
    rw [← e]; infer_instance
  · intro h; have := h; infer_instance⟩
/- discriminant -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; rename_i h; exact (by obtain ⟨_, y, _, h1, _⟩ := h; exact IsUnit.of_mul_eq_one y h1), by
  unfold claim3; intro R _ W V u r s t C a b hu hC h; obtain ⟨rfl, rfl, rfl⟩ := h; have hu : IsUnit u := by obtain ⟨_, y, _, h1, _⟩ := hu; exact IsUnit.of_mul_eq_one y h1
  have hc : (C.u : R) = u := by rw [hC]; simp [hu]
  have hi : u * ((C.u⁻¹ : Rˣ) : R) = 1 := by rw [← hc]; exact C.u.mul_inv
  rw [WeierstrassCurve.variableChange_Δ, ← mul_assoc, ← mul_pow, hi, one_pow, one_mul]⟩
/- firstcoefficient -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; rename_i h; exact ⟨by obtain ⟨_, y, _, h1, _⟩ := h; exact IsUnit.of_mul_eq_one y h1, fun _ _ => ⟨.inl rfl, fun _ => .inl rfl⟩⟩, by
  unfold claim4; intro R _ W V u r s t C a b hu hC h; obtain ⟨rfl, rfl, rfl⟩ := h; have hu : IsUnit u := by obtain ⟨_, y, _, h1, _⟩ := hu; exact IsUnit.of_mul_eq_one y h1
  have hc : (C.u : R) = u := by rw [hC]; simp [hu]
  have hi : u * ((C.u⁻¹ : Rˣ) : R) = 1 := by rw [← hc]; exact C.u.mul_inv
  have hs : C.s = s := by rw [hC]
  simp only [ite_true]; rw [WeierstrassCurve.variableChange_a₁, ← mul_assoc, hi, one_mul, hs]⟩

end GapSortJF40.Proofs
