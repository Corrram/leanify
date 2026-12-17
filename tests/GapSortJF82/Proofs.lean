import GapSortJF82.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF82.Proofs
open GapSortJF82 Leanify.Types CategoryTheory AlgebraicGeometry

/- componentsexist -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ W u hu; obtain ⟨_, u⟩ := u; replace hu := hu.symm; subst hu; obtain ⟨p, q, h⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq u; exact ⟨p, q, congrArg (Sigma.mk _) h.symm⟩⟩
/- affinepolynomial -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ W u hu p J hJ h1 h2; subst h1; subst h2; obtain ⟨_, J⟩ := J; replace hJ := hJ.symm; subst hJ; exact ⟨rfl, by have e : WeierstrassCurve.Affine.CoordinateRing.mk W (WeierstrassCurve.Affine.polynomial W) = 0 := AdjoinRoot.mk_self; show WeierstrassCurve.Affine.CoordinateRing.mk W (WeierstrassCurve.Affine.polynomial W) ∈ J; rw [e]; exact J.zero_mem⟩⟩
/- linebasechange -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro S _ R _ f hf; intros; exact ⟨hf, fun _ => hf⟩, by
  unfold claim2; intro S _ R _ f hf W V a u hu v hv h; obtain ⟨h1, rfl, rfl⟩ := h; have hd : ∃ g : R →+* S, ⇑g = f := hf
  replace h1 := h1.trans (dite_eq_left hd); have e : JFCurveFunctionMapOf ⟨W, WeierstrassCurve.Affine.CoordinateRing.XClass W a⟩ f = _ := dite_eq_left hd
  refine Eq.trans ?_ e.symm; delta JFCurveFunctionMapOf at e; subst h1
  refine congrArg (Sigma.mk _) ?_; rw [show f a = hd.choose a from (congrFun hd.choose_spec a).symm]
  simp only [WeierstrassCurve.Affine.CoordinateRing.XClass]; erw [WeierstrassCurve.Affine.CoordinateRing.map_mk]; simp⟩

end GapSortJF82.Proofs
