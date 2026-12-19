import GapUnblockJB1706.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1706.Proofs
open GapUnblockJB1706 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.v (((SSet.prodStdSimplex.isoNerve.{0} z.m z.n).app z.k).toEquiv.symm_apply_apply z.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ((SSet.prodStdSimplex.isoNerve.{0} z.m z.n).app z.k).inv_hom_id⟩

end GapUnblockJB1706.Proofs
