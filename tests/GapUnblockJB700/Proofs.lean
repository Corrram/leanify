import GapUnblockJB700.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB700.Proofs
open GapUnblockJB700 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  exact ExteriorAlgebra.GradedAlgebra.ι_sq_zero R z.M z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ z
  exact map_neg (TensorAlgebra.GradedAlgebra.ι R z.M) z.x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ z
  exact TensorAlgebra.ofDirectSum_toDirectSum z.t⟩

end GapUnblockJB700.Proofs
