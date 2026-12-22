import GapUnblockJB431.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB431.Proofs
open GapUnblockJB431 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact ProbabilityTheory.isLocalizingSequence_const_top p.F p.μ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact p.2.property.isLocalizingSequence_localSeq⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact p.2.property.isLocalizingSequence_localSeq.toIsPreLocalizingSequence⟩

end GapUnblockJB431.Proofs
