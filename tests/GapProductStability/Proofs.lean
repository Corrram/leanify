import GapProductStability.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapProductStability.Proofs
open GapProductStability Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c W A h
  let _ := A.sh
  have t : (UMorphismPropertyOf W).IsStableUnderProductsOfShape A.I := h.1
  change (UMorphismPropertyOf W) (CategoryTheory.Limits.Pi.map A.f)
  exact CategoryTheory.MorphismProperty.limMap _ (fun ⟨i⟩ => h.2 i)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c W A h
  let _ := A.sh
  have t : (UMorphismPropertyOf W).IsStableUnderCoproductsOfShape A.I := h.1
  change (UMorphismPropertyOf W) (CategoryTheory.Limits.Sigma.map A.f)
  exact CategoryTheory.MorphismProperty.colimMap _ (fun ⟨i⟩ => h.2 i)⟩

end GapProductStability.Proofs
