import GapSortJF75.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF75.Proofs
open GapSortJF75 Leanify.Types CategoryTheory AlgebraicGeometry

/- chosencover -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X i; exact inferInstanceAs (AlgebraicGeometry.IsAffine (X.affineCover.X i))⟩
/- affinerefinement -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X E hE i; exact AlgebraicGeometry.isAffine_Spec _⟩
/- refinementfiner -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X E hE; exact ⟨rfl, ⟨E.2.fromAffineRefinement⟩⟩⟩
/- finiteaffinecover -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X E hE h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨h1, h2⟩ := h; have : Finite E.I₀ := h1; have h3 : ∀ i, CompactSpace (E.X i) := fun i => by have : AlgebraicGeometry.IsAffine (E.X i) := h2 i; infer_instance
  exact E.compactSpace⟩
/- coversink -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X E hE; exact inferInstanceAs (AlgebraicGeometry.QuasiCompactCover E.2.toPreZeroHypercover)⟩
/- finitesubcover -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intro X E hE F hF h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; exact h, by
  unfold claim5; intro X E hE F hF h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨h, rfl⟩ := h; have hc : CompactSpace X := h; have e : JFFiniteSubcoverOf ⟨X, E⟩ = _ := dite_eq_left hc; delta JFFiniteSubcoverOf at e; rw [e]; exact inferInstanceAs (Finite E.finiteSubcover.I₀)⟩
/- subcoverfiner -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intro X E hE F hF h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; exact h, by
  unfold claim6; intro X E hE F hF h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨h, rfl⟩ := h; have hc : CompactSpace X := h; have e : JFFiniteSubcoverOf ⟨X, E⟩ = _ := dite_eq_left hc; delta JFFiniteSubcoverOf at e; rw [e]; exact ⟨rfl, ⟨{ s₀ := fun x => E.idx x.1, h₀ := fun x => 𝟙 _, w₀ := fun x => CategoryTheory.Category.id_comp _ }⟩⟩⟩
/- commonrefinement -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intro X E hE F hF; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; simp, by
  unfold claim7; intro X E hE F hF; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; have e : JFOpenCoverInterOf ⟨X, E⟩ ⟨X, F⟩ = _ := dite_eq_left rfl; delta JFOpenCoverInterOf at e; rw [e]; exact ⟨⟨rfl, ⟨CategoryTheory.PreZeroHypercover.interFst _ _⟩⟩, ⟨rfl, ⟨CategoryTheory.PreZeroHypercover.interSnd _ _⟩⟩⟩⟩
/- refinementfinite -/
theorem proof8 : obligation8 := ⟨by unfold meaningful8; intro X E hE F hF; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; intros; exact rfl, by
  unfold claim8; intro X E hE F hF h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; obtain ⟨h1, h2⟩ := h; have : Finite E.I₀ := h1; have : Finite F.I₀ := h2; have e : JFOpenCoverInterOf ⟨X, E⟩ ⟨X, F⟩ = _ := dite_eq_left rfl; delta JFOpenCoverInterOf at e; rw [e]; exact inferInstanceAs (Finite (E.I₀ × F.I₀))⟩
/- unionfinite -/
theorem proof9 : obligation9 := ⟨by unfold meaningful9; intro X E hE F hF; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; intros; exact rfl, by
  unfold claim9; intro X E hE F hF h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; obtain ⟨h1, h2⟩ := h; have : Finite E.I₀ := h1; have : Finite F.I₀ := h2; have e : JFOpenCoverSumOf ⟨X, E⟩ ⟨X, F⟩ = _ := dite_eq_left rfl; delta JFOpenCoverSumOf at e; rw [e]; exact inferInstanceAs (Finite (E.I₀ ⊕ F.I₀))⟩
/- unionaffine -/
theorem proof10 : obligation10 := ⟨by unfold meaningful10; intro X E hE F hF; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; exact rfl, by
  unfold claim10; intro X E hE F hF; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; have e : JFOpenCoverSumOf ⟨X, E⟩ ⟨X, F⟩ = _ := dite_eq_left rfl; delta JFOpenCoverSumOf at e; rw [e]; exact ⟨fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩, fun h => fun | .inl i => h.1 i | .inr i => h.2 i⟩⟩
/- disjointunion -/
theorem proof11 : obligation11 := ⟨by unfold meaningful11; intro X E hE F hF G hG; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; exact rfl, by
  unfold claim11; intro X E hE F hF G hG h; subst h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; have e : JFOpenCoverSumOf ⟨X, E⟩ ⟨X, F⟩ = _ := dite_eq_left rfl; delta JFOpenCoverSumOf at e; rw [e]; exact ⟨rfl, ⟨CategoryTheory.PreZeroHypercover.sumInl _ _⟩⟩⟩
/- finertransitive -/
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X E hE F hF G hG h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; obtain ⟨_, G⟩ := G; replace hG := hG.symm; subst hG; obtain ⟨⟨_, ⟨a⟩⟩, ⟨_, ⟨b⟩⟩⟩ := h; exact ⟨rfl, ⟨a ≫ b⟩⟩⟩
/- finestcommon -/
theorem proof13 : obligation13 := ⟨by unfold meaningful13; intro X E hE F hF G hG H hH; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; exact rfl, by
  unfold claim13; intro X E hE F hF G hG H hH h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; obtain ⟨_, G⟩ := G; replace hG := hG.symm; subst hG; obtain ⟨rfl, ⟨_, ⟨a⟩⟩, ⟨_, ⟨b⟩⟩⟩ := h; have e : JFOpenCoverInterOf ⟨X, E⟩ ⟨X, F⟩ = _ := dite_eq_left rfl; delta JFOpenCoverInterOf at e; rw [e]; exact ⟨rfl, ⟨CategoryTheory.PreZeroHypercover.interLift a b⟩⟩⟩

end GapSortJF75.Proofs
