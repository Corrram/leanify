import GapBimoduleWhiskeringSquares.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBimoduleWhiskeringSquares.Proofs
open GapBimoduleWhiskeringSquares Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.m
  let := S.h
  let := S.l
  let := S.r
  exact Bimod.whisker_exchange_bimod S.f S.g⟩

end GapBimoduleWhiskeringSquares.Proofs
