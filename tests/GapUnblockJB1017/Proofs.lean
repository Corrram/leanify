import GapUnblockJB1017.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1017.Proofs
open GapUnblockJB1017 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact ExteriorAlgebra.prodEquivTensor_symm_apply_tmul_ιMulti _ _ _ _ _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ExteriorAlgebra.GradedAlgebra.liftι_eq _ _ _ _⟩

end GapUnblockJB1017.Proofs
