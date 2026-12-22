import GapReflexiveCoequalizerLegs.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReflexiveCoequalizerLegs.Proofs
open GapReflexiveCoequalizerLegs Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.r
  let := S.h
  exact CategoryTheory.Limits.ι_colimitOfIsReflexivePairIsoCoequalizer_hom (f := S.f) (g := S.g)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let := S.r
  let := S.h
  exact CategoryTheory.Limits.π_colimitOfIsReflexivePairIsoCoequalizer_inv (f := S.f) (g := S.g)⟩

end GapReflexiveCoequalizerLegs.Proofs
