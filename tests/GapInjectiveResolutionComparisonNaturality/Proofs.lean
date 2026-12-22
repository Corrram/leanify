import GapInjectiveResolutionComparisonNaturality.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInjectiveResolutionComparisonNaturality.Proofs
open GapInjectiveResolutionComparisonNaturality Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.h
  let := S.d
  let := S.b
  let := S.u
  exact CategoryTheory.InjectiveResolution.isoRightDerivedToHomotopyCategoryObj_hom_naturality S.f S.P S.Q S.g S.w S.F⟩

end GapInjectiveResolutionComparisonNaturality.Proofs
