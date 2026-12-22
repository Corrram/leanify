import GapUnblockJB1720.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1720.Proofs
open GapUnblockJB1720 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.cat
  exact congrArg z.v ((HomotopicalAlgebra.Precylinder.LeftHomotopy.fullSubcategoryEquiv (Q := z.Q) (f := z.f) (g := z.g)).symm_apply_apply z.h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

end GapUnblockJB1720.Proofs
