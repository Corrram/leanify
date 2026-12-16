import GapSortJF14.Article
import Mathlib.CategoryTheory.Sites.Subcanonical

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF14.Proofs
open GapSortJF14 Leanify.Types CategoryTheory

/- opensubset -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact (CategoryTheory.Functor.obj _ _ : TopologicalSpace.Opens _).2⟩
/- openssub -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ O _ inst _
  let F := JFOpensCategoryOf.toOpens (X := X) (O := O)
  let G := JFOpensCategoryOf.ofOpens (X := X) (O := O)
  let e : O ≌ TopologicalSpace.Opens X := CategoryTheory.Equivalence.mk F G (CategoryTheory.eqToIso JFOpensCategoryOf.to_of.symm) (CategoryTheory.eqToIso JFOpensCategoryOf.of_to)
  have : F.IsEquivalence := e.isEquivalence_functor
  have : (Opens.grothendieckTopology X).Subcanonical := .of_isSheaf_yoneda_obj _ fun Y U S hS x hx => by
    refine ⟨CategoryTheory.homOfLE fun p hp => ?_, fun _ _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨V, f, hf, hV⟩ := hS p hp
    exact (x f hf).le hV
  exact CategoryTheory.GrothendieckTopology.subcanonical_of_full_of_faithful F _ (Opens.grothendieckTopology X)⟩

end GapSortJF14.Proofs
