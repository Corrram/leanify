import GapChosenEndMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapChosenEndMaps.Proofs
open GapChosenEndMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A h
  let _ := A.2.1
  have : CategoryTheory.IsIso A.2.2.2.2 := h
  exact CategoryTheory.Functor.map_isIso (CategoryTheory.Limits.chosenEndFunctor (J := A.1) (C := C)) A.2.2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A h
  let _ := A.2.1
  have : CategoryTheory.IsIso A.2.2.2.2 := h
  exact CategoryTheory.Functor.map_isIso (CategoryTheory.Limits.chosenCoendFunctor (J := A.1) (C := C)) A.2.2.2.2⟩

end GapChosenEndMaps.Proofs
