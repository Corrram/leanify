import GapSpectralQuadrantSupport.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpectralQuadrantSupport.Proofs
open GapSpectralQuadrantSupport Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro C c h S ⟨u⟩ r hr p q (hp | hq)
  · apply CategoryTheory.Abelian.SpectralObject.isZero_spectralSequence_page_X_of_isZero_H' _ _ _ hr
    apply S.isZero₂_of_isFirstQuadrant
    simp
    lia
  · apply CategoryTheory.Abelian.SpectralObject.isZero_spectralSequence_page_X_of_isZero_H' _ _ _ hr
    apply S.isZero₁_of_isFirstQuadrant
    simp
    lia⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro C c h S ⟨u⟩ r hr p q (hp | hq)
  · apply CategoryTheory.Abelian.SpectralObject.isZero_spectralSequence_page_X_of_isZero_H' _ _ _ hr
    apply S.isZero₂_of_isThirdQuadrant
    simp
    lia
  · apply CategoryTheory.Abelian.SpectralObject.isZero_spectralSequence_page_X_of_isZero_H' _ _ _ hr
    apply S.isZero₁_of_isThirdQuadrant
    simp
    lia⟩

end GapSpectralQuadrantSupport.Proofs
