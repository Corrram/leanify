import GapUnblockJB669.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB669.Proofs
open GapUnblockJB669 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  let _ := z.add
  let _ := z.modu
  simp [Algebra.TensorProduct.equivPiOfFiniteBasis, mul_comm]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ z
  let _ := z.add
  let _ := z.modu
  simp [Algebra.TensorProduct.equivFinsuppOfBasis, mul_comm]⟩

end GapUnblockJB669.Proofs
