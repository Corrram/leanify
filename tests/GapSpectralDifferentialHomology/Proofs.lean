import GapSpectralDifferentialHomology.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpectralDifferentialHomology.Proofs
open GapSpectralDifferentialHomology Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h S
  exact (S.X.dHomologyIso S.a S.b S.c S.d S.e S.f S.g (S.b ≫ S.c) rfl (S.e ≫ S.f) rfl S.n (S.n+1) (S.n+1+1) (S.n+1+1+1) (S.n+1+1+1+1) rfl rfl rfl rfl).isIso_hom⟩

end GapSpectralDifferentialHomology.Proofs
