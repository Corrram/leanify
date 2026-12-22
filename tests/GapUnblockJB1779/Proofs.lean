import GapUnblockJB1779.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1779.Proofs
open GapUnblockJB1779 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.lo
  exact (Matrix.invertibleOfFromBlocksZero₁₂Invertible z.A z.C z.D).1.invOf_mul_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.up
  exact (Matrix.invertibleOfFromBlocksZero₂₁Invertible z.A z.B z.D).2.mul_invOf_self⟩

end GapUnblockJB1779.Proofs
