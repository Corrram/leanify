import GapSpectralPageComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpectralPageComparisons.Proofs
open GapSpectralPageComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h S
  exact (S.X.cokernelSequenceCyclesEIso S.a S.b S.c S.n (S.n+1) (S.n+1+1) rfl rfl).isIso_hom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h S
  exact (S.X.kernelSequenceOpcyclesEIso S.a S.b S.c S.n (S.n+1) (S.n+1+1) rfl rfl).isIso_hom⟩

end GapSpectralPageComparisons.Proofs
