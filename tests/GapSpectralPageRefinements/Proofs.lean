import GapSpectralPageRefinements.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpectralPageRefinements.Proofs
open GapSpectralPageRefinements Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h S q
  let _ := S.pre
  exact S.X.isIso_mapFourδ₂Toδ₁' S.i S.j S.k S.l S.m S.a S.b S.c S.d S.n (S.n+1) (S.n+1+1) q.1 q.2 rfl rfl⟩

end GapSpectralPageRefinements.Proofs
