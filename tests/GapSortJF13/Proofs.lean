import GapSortJF13.Article
import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveSheaves
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.CategoryTheory.Sites.Subcanonical

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF13.Proofs
open GapSortJF13 Leanify.Types CategoryTheory

/- coherentfiner -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ _ J h; subst h
  have e : (CategoryTheory.regularCoverage C).toPrecoverage.toGrothendieck ≤ CategoryTheory.coherentTopology C := by
    refine CategoryTheory.Precoverage.toGrothendieck_le_iff_le_toPrecoverage.2 fun X R hR => ?_
    obtain ⟨Y, f, hR, hf⟩ := hR
    rw [CategoryTheory.GrothendieckTopology.mem_toPrecoverage_iff, CategoryTheory.coherentTopology, ← CategoryTheory.Coverage.toGrothendieck_toPrecoverage]
    exact CategoryTheory.Precoverage.generate_mem_toGrothendieck ⟨Unit, inferInstance, _, _, hR, inferInstance⟩
  rwa [CategoryTheory.Coverage.toGrothendieck_toPrecoverage] at e⟩
/- coherentsub -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact inferInstanceAs (CategoryTheory.GrothendieckTopology.Subcanonical _)⟩
/- regularsub -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact inferInstanceAs (CategoryTheory.GrothendieckTopology.Subcanonical _)⟩
/- extensivesub -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ _; exact inferInstanceAs (CategoryTheory.extensiveTopology C).Subcanonical⟩
/- oversub -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ J X h; have := h
  exact CategoryTheory.GrothendieckTopology.subcanonical_of_full_of_faithful (CategoryTheory.Functor.id (CategoryTheory.Over X)) ((CategoryTheory.Functor.id (CategoryTheory.Over X)).restrictedTopology (J.over X)) (J.over X)⟩

end GapSortJF13.Proofs
