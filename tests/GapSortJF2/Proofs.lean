import GapSortJF2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF2.Proofs
open GapSortJF2 Leanify.Types CategoryTheory

/- nonsingularon -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact h.1⟩
/- affineneg -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; exact (WeierstrassCurve.Affine.equation_neg _ _).2 h⟩
/- affinenegneg -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rfl⟩
/- addpolynomial -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ W P l x q h
  obtain ⟨h1, h2, h3⟩ := h; subst h3; rw [h2]
  have h1 := (WeierstrassCurve.Affine.equation_iff' _ _).1 h1
  simp [WeierstrassCurve.Affine.addPolynomial_eq, Cubic.toPoly]
  linear_combination h1⟩
/- ellipticnonsingular -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i hE _ h; have := hE; exact (WeierstrassCurve.Affine.equation_iff_nonsingular).1 h⟩
/- slope -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; rename_i h1 h2 e1 e2 hne; subst e1 e2; exact ⟨h1, h2, fun h => hne h.1⟩, by
  unfold claim5; classical
  intro K _ W P Q l x y u v h1 h2 e1 e2 h; obtain ⟨hne, rfl⟩ := h; subst e1 e2; show WeierstrassCurve.Affine.slope W x u y v * (x - u) = y - v; rw [WeierstrassCurve.Affine.slope_of_X_ne hne, div_mul_cancel₀ _ (sub_ne_zero.2 hne)]⟩
/- affinesum -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intros; rename_i h1 h2 e1 e2 hne; subst e1 e2; exact ⟨h1.1, h2.1, fun h => hne h.1⟩, by
  unfold claim6; classical
  intros; rename_i h1 h2 e1 e2 hne; subst e1 e2; exact WeierstrassCurve.Affine.nonsingular_add h1 h2 fun h => hne h.1⟩

end GapSortJF2.Proofs
