import GapSpectralEndpoints.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpectralEndpoints.Proofs
open GapSpectralEndpoints Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h A
  let _ := A.ord
  intro _ a b d e f g i j k l m u v w r s
  exact CategoryTheory.Abelian.SpectralObject.mapFourδ₁Toδ₀'_comp A.X a b d e f g i j k l m u v w r s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h A
  let _ := A.ord
  intro _ a b d e f g i j k l m u v w r s
  exact CategoryTheory.Abelian.SpectralObject.mapFourδ₄Toδ₃'_comp A.X a b d e f g i j k l m u v w r s⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c h A
  let _ := A.ord
  intro _ a b d e f g i j k l m u v w r s
  exact CategoryTheory.Abelian.SpectralObject.mapFourδ₁Toδ₀'_mapFourδ₃Toδ₃' A.X a b d e f g i j k l m u v w r s⟩

end GapSpectralEndpoints.Proofs
