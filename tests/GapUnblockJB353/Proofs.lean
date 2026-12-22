import GapUnblockJB353.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB353.Proofs
open GapUnblockJB353 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ _ b
  rcases b with ⟨n,b⟩
  apply congrArg (Sigma.mk n)
  apply DFunLike.coe_injective
  rw [HilbertBasis.coe_toOrthonormalBasis,OrthonormalBasis.coe_toHilbertBasis]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ _ b
  rcases b with ⟨n,b⟩
  apply congrArg (Sigma.mk n)
  apply DFunLike.coe_injective
  rw [OrthonormalBasis.coe_toHilbertBasis,HilbertBasis.coe_toOrthonormalBasis]⟩

end GapUnblockJB353.Proofs
