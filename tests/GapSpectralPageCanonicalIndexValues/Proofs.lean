import GapSpectralPageCanonicalIndexValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpectralPageCanonicalIndexValues.Proofs
open GapSpectralPageCanonicalIndexValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.p
  let := S.a
  exact (Abelian.SpectralObject.SpectralSequence.pageXIso S.X S.d S.r S.h S.x (S.d.i₀ S.r S.x S.h) (S.d.i₁ S.x) (S.d.i₂ S.x) (S.d.i₃ S.r S.x S.h) rfl rfl rfl rfl (S.d.deg S.x - 1) (S.d.deg S.x) (S.d.deg S.x + 1) rfl (by lia) rfl).hom_inv_id⟩

end GapSpectralPageCanonicalIndexValues.Proofs
