import GapSpectralDifferentialSequences.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpectralDifferentialSequences.Proofs
open GapSpectralDifferentialSequences Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h A
  exact A.X.dKernelSequence_exact A.a A.b A.c A.d A.e _ rfl A.n (A.n+1) (A.n+1+1) (A.n+1+1+1) rfl rfl rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h A
  exact A.X.dCokernelSequence_exact A.a A.b A.c A.d A.e _ rfl A.n (A.n+1) (A.n+1+1) (A.n+1+1+1) rfl rfl rfl⟩

end GapSpectralDifferentialSequences.Proofs
