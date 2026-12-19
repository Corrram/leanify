import GapUnblockJB1004.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1004.Proofs
open GapUnblockJB1004 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w (ExteriorAlgebra.liftAlternating_apply_ιMulti z.f z.t)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ExteriorAlgebra.liftAlternating_one _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact ExteriorAlgebra.liftAlternating_ι _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact ExteriorAlgebra.liftAlternatingEquiv.symm_apply_apply _⟩

end GapUnblockJB1004.Proofs
