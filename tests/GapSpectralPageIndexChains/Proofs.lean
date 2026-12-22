import GapSpectralPageIndexChains.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpectralPageIndexChains.Proofs
open GapSpectralPageIndexChains Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro S
  let := S.p
  exact ⟨S.d.le₀₁ S.r S.x S.h, S.d.le₁₂ S.x, S.d.le₂₃ S.r S.x S.h⟩⟩

end GapSpectralPageIndexChains.Proofs
