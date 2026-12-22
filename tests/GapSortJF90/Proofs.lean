import GapSortJF90.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF90.Proofs
open GapSortJF90 Leanify.Types CategoryTheory AlgebraicGeometry

/- inverseidentity -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro X _ f F h; have h : f = id := funext h; rw [h]; exact continuous_id, by
  unfold claim0; intro X _ f F h; have h : f = id := funext h; subst h; have e : JFTopPullbackOf F id = _ := dite_eq_left continuous_id; delta JFTopPullbackOf at e; rw [e]
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction Type (𝟙 (TopCat.of X))
  let e : TopCat.Sheaf.pushforward Type (𝟙 (TopCat.of X)) ≅ CategoryTheory.Functor.id _ := CategoryTheory.NatIso.ofComponents (fun G => CategoryTheory.ObjectProperty.isoMk _ (CategoryTheory.NatIso.ofComponents (fun U => CategoryTheory.Iso.refl _) (by intro U V i; simp only [CategoryTheory.Iso.refl_hom]; rfl))) (by intro F G f; apply CategoryTheory.ObjectProperty.hom_ext; ext U; rfl)
  exact ⟨((CategoryTheory.Adjunction.leftAdjointUniq a (CategoryTheory.Adjunction.ofNatIsoRight CategoryTheory.Adjunction.id e.symm)).app F)⟩⟩
/- directskyscraper -/
unseal Leanify.Types.JFSetCatOf in
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; assumption, by
  unfold claim1; classical
  intro A Y _ X _ f hf x F G h; obtain ⟨rfl, rfl⟩ := h; have e : JFTopPushforwardOf (skyscraperSheaf (X := TopCat.of X) x (A : Type)) f = _ := dite_eq_left hf; delta JFTopPushforwardOf at e; rw [e]
  refine ⟨CategoryTheory.ObjectProperty.isoMk _ (CategoryTheory.NatIso.ofComponents (fun U => ?_) ?_)⟩
  · exact CategoryTheory.Iso.refl _
  · intro U V i; simp only [CategoryTheory.Iso.refl_hom]; rfl⟩

end GapSortJF90.Proofs
