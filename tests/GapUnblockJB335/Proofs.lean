import GapUnblockJB335.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB335.Proofs
open GapUnblockJB335 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let := p.hk
  let := p.hl
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro k
  infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro k h
  let : ProbabilityTheory.IsMarkovKernel k.2.2 := h
  infer_instance⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro k h
  exact ⟨Or.inr h⟩⟩

end GapUnblockJB335.Proofs
