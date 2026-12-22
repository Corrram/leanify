import GapUnblockJB339.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB339.Proofs
open GapUnblockJB339 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let := p.hμ
  let := p.hk
  exact congrArg (fun m => (⟨p.X,m⟩ : JBSpaceMeasureOf)) (MeasureTheory.Measure.fst_compProd p.μ p.k)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let := p.hμ
  let := p.hk
  infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  let := p.hμ
  let := p.hk
  constructor
  rw [MeasureTheory.Measure.fst_compProd]⟩

end GapUnblockJB339.Proofs
