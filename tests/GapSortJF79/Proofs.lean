import GapSortJF79.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF79.Proofs
open GapSortJF79 Leanify.Types CategoryTheory AlgebraicGeometry

/- mapdomain -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X Y f r hr U hU V hV h; obtain ⟨_, V⟩ := V; replace hV := hV.symm; subst hV; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, le_trans (le_top : V ≤ ⊤) (AlgebraicGeometry.Scheme.PartialMap.le_domain_toRationalMap (AlgebraicGeometry.Scheme.Hom.toPartialMap (show AlgebraicGeometry.Scheme.Hom X Y from f)))⟩⟩
/- identitythen -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; subst_vars; rfl, by
  unfold claim1; intro X Y f r hr s hs h; obtain ⟨rfl, rfl⟩ := h; have e : JFRationalCompHomOf (JFIdentityRationalOf X) f = _ := dite_eq_left rfl; delta JFRationalCompHomOf at e; rw [e]; exact congrArg (Sigma.mk (X, Y)) (AlgebraicGeometry.Scheme.RationalMap.id_compHom _)⟩
/- domaindense -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X Y r hr; exact r.2.dense_domain⟩
/- mapthen -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; subst_vars; rfl, by
  unfold claim3; intro X Y Z f g k r hr s hs h1 h2 h3; subst h1; subst h2; subst h3; have e : JFRationalCompHomOf ⟨(X, Y), AlgebraicGeometry.Scheme.Hom.toRationalMap (show AlgebraicGeometry.Scheme.Hom X Y from f)⟩ g = _ := dite_eq_left rfl; delta JFRationalCompHomOf at e; rw [e]; exact congrArg (Sigma.mk (X, Z)) rfl⟩
/- mapondense -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intro X Y Z r hr f U hU V hV h1 h2; exact ⟨h2, h1⟩, by
  unfold claim4; intro X Y Z r hr f U hU V hV h; obtain ⟨_, U⟩ := U; replace hU := hU.symm; subst hU; obtain ⟨h1, rfl, rfl, rfl⟩ := h; have h : U.toScheme = U.toScheme ∧ Dense (U : Set X) := ⟨rfl, h1⟩; have e : JFPartialMapRationalOf f ⟨X, U⟩ = _ := dite_eq_left h; delta JFPartialMapRationalOf at e; rw [e]; exact ⟨rfl, AlgebraicGeometry.Scheme.PartialMap.le_domain_toRationalMap (X := X) (Y := Y) ⟨U, h1, _⟩⟩⟩

end GapSortJF79.Proofs
