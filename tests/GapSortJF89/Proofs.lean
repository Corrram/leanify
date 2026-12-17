import GapSortJF89.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF89.Proofs
open GapSortJF89 Leanify.Types CategoryTheory AlgebraicGeometry

/- functionsflasque -/
unseal Leanify.Types.JFSetCatOf in
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; subst_vars; classical
  refine ⟨fun {U V} i => (CategoryTheory.epi_iff_surjective _).2 fun s => ?_⟩
  refine ⟨fun x => if h : x.1 ∈ V.unop then s ⟨x.1, h⟩ else ⟨Classical.arbitrary _, trivial⟩, ?_⟩
  funext x
  exact dite_eq_left x.2⟩
/- skyscraperflasque -/
unseal Leanify.Types.JFSetCatOf in
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; classical
  intro A B _ X _ x h; subst h
  have : CategoryTheory.Epi (CategoryTheory.Limits.terminalIsTerminal.from ((Set.univ : Set B) : Type)) := (CategoryTheory.epi_iff_surjective _).2 fun y => ⟨⟨Classical.arbitrary B, trivial⟩, by
    have : Subsingleton (CategoryTheory.Limits.terminal Type) := (CategoryTheory.Limits.Types.terminalIso.{0}).toEquiv.subsingleton
    exact Subsingleton.elim _ _⟩
  exact isFlasque_skyscraperSheaf_of_epi_from _ _⟩
/- directflasque -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; assumption, by
  unfold claim2; intro Y _ X _ f hf F h; have e : JFTopPushforwardOf F f = _ := dite_eq_left hf; delta JFTopPushforwardOf at e; rw [e]; have : TopCat.Sheaf.IsFlasque F := h; infer_instance⟩
/- discreteflasque -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; assumption, by
  unfold claim3; intro Y _ X _ _ f hf F h; subst h; have e : JFTopPushforwardOf (TopCat.sheafToTop (X := TopCat.of X) (TopCat.of Y)) f = _ := dite_eq_left hf; delta JFTopPushforwardOf at e; rw [e]
  suffices h : TopCat.Sheaf.IsFlasque (TopCat.sheafToTop (X := TopCat.of X) (TopCat.of Y)) by infer_instance
  classical
  refine ⟨fun {U V} i => (CategoryTheory.epi_iff_surjective _).2 fun s => ?_⟩
  refine ⟨TopCat.ofHom ⟨fun x => if h : x.1 ∈ V.unop then s.hom ⟨x.1, h⟩ else f x.1, by
    have : DiscreteTopology (U.unop) := inferInstanceAs (DiscreteTopology {x : X // x ∈ U.unop})
    exact continuous_of_discreteTopology⟩, ?_⟩
  refine TopCat.hom_ext (ContinuousMap.ext fun x => ?_)
  exact dite_eq_left x.2⟩

end GapSortJF89.Proofs
