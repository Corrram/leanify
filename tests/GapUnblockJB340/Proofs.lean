import GapUnblockJB340.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB340.Proofs
open GapUnblockJB340 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro ⟨X,m⟩
  exact congrArg (fun μ => (⟨X,μ⟩ : JBSpaceMeasureOf)) (MeasureTheory.Measure.join_dirac m)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let := p.size
  let := p.code
  let := p.h
  exact congrArg (fun μ => (⟨MeasCat.of (∀ i, p.X i),μ⟩ : JBSpaceMeasureOf)) (MeasureTheory.Measure.pi'_eq_pi p.μ)⟩

end GapUnblockJB340.Proofs
