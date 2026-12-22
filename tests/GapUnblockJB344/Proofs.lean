import GapUnblockJB344.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB344.Proofs
open GapUnblockJB344 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro f
  exact (FourierTransform.fourierEquiv ℂ JBComplexSchwartzOf).symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  rfl⟩

end GapUnblockJB344.Proofs
