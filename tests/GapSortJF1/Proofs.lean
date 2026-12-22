import GapSortJF1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF1.Proofs
open GapSortJF1 Leanify.Types CategoryTheory

/- brelation -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; simp, by
  unfold claim0; intros; subst_vars; simpa [JFWBInvariantOf] using WeierstrassCurve.b_relation _⟩
/- crelation -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; simp, by
  unfold claim1; intros; subst_vars; simpa [JFWCInvariantOf] using WeierstrassCurve.c_relation _⟩
/- ellipticunit -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ W h; exact isUnitIn_univ.2 h.isUnit⟩
/- shortnf -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; simp, by
  unfold claim3; intro R _ W h; have := h; simp⟩
/- shortbtwo -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; simp, by
  unfold claim4; intro R _ W h; have := h; simp⟩
/- chartwo -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; simp, by
  unfold claim5; intro R _ W h; have := h; simp⟩
/- chartwozero -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intros; simp, by
  unfold claim6; intro R _ W h; have := h; simp⟩
/- charthree -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ W h; have := h; exact (inferInstance : W.IsCharNeTwoNF)⟩
/- charnetwo -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro R _ W h; have := h; exact (inferInstance : W.IsCharNeTwoNF)⟩
/- ellipticdisc -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro K _ W h; exact h.isUnit.ne_zero⟩
/- jinvariant -/
theorem proof10 : obligation10 := ⟨by unfold meaningful10; intro K _ E hE j; refine ⟨hE, ?_⟩; intros; exact Or.inl rfl, by
  unfold claim10; intro K _ E hE j hj d hd c hc; have := hE; subst hj hd hc; have h1 : (↑E.Δ'⁻¹ : K) * E.Δ = 1 := by rw [← E.coe_Δ']; exact Units.inv_mul _
  have e : E.j = ↑E.Δ'⁻¹ * E.c₄ ^ 3 := rfl
  simp only [dite_eq_left hE, e, ite_true]; linear_combination E.c₄ ^ 3 * h1⟩

end GapSortJF1.Proofs
