import GapUnblockJB1331.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1331.Proofs
open GapUnblockJB1331 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact CliffordAlgebra.GradedAlgebra.ι_sq_scalar z.Q z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact CliffordAlgebra.even.lift.aux_ι (CliffordAlgebra.even.ι z.Q) z.x z.x⟩

end GapUnblockJB1331.Proofs
