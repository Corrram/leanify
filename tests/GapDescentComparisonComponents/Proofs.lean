import GapDescentComparisonComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDescentComparisonComponents.Proofs
open GapDescentComparisonComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  simp only [Pseudofunctor.DescentData.pullFunctorIso, Pseudofunctor.DescentData.isoMk, Pseudofunctor.DescentData.iso, NatIso.ofComponents_hom_app]
  congr 1
  exact S.w S.j⟩

end GapDescentComparisonComponents.Proofs
