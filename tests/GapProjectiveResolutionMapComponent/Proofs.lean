import GapProjectiveResolutionMapComponent.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapProjectiveResolutionMapComponent.Proofs
open GapProjectiveResolutionMapComponent Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.o
  let := S.h
  exact S.t.hom_f_zero_comp_π_f_zero⟩

end GapProjectiveResolutionMapComponent.Proofs
