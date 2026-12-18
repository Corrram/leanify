import GapUnblockJB341.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB341.Proofs
open GapUnblockJB341 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p h
  let := p.count
  exact ProbabilityTheory.IsSetBernoulli.ae_subset h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  let := p.size
  let := p.dec
  infer_instance⟩

end GapUnblockJB341.Proofs
