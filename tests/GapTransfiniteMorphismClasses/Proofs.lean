import GapTransfiniteMorphismClasses.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTransfiniteMorphismClasses.Proofs
open GapTransfiniteMorphismClasses Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c W X Y f h
  exact CategoryTheory.MorphismProperty.le_transfiniteCompositions.{0} (UMorphismPropertyOf W) f h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c W h
  let _ : CategoryTheory.MorphismProperty.HasSmallObjectArgument.{0} (UMorphismPropertyOf W) := h
  exact congrArg USetOfMorphisms (CategoryTheory.MorphismProperty.llp_rlp_of_hasSmallObjectArgument.{0} (UMorphismPropertyOf W))⟩

end GapTransfiniteMorphismClasses.Proofs
