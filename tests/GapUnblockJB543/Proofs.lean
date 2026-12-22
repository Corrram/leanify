import GapUnblockJB543.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB543.Proofs
open GapUnblockJB543 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact congrArg (JBSingularCellOf.mk p.X p.n) ((p.X.toSSetObjEquiv p.n).symm_apply_apply p.a)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact congrArg (JBTopologicalCellOf.mk p.X p.n) ((p.X.toSSetObjEquiv p.n).apply_symm_apply p.f)⟩

end GapUnblockJB543.Proofs
