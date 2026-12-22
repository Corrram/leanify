import GapUnblockJB2001.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2001.Proofs
open GapUnblockJB2001 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact (ContinuousLinearMap.FredholmPackage.mk (u := z.f) (FredholmDecomposition.mk z.d.decDom.X₀ z.d.decDom.X₁ z.d.decDom.isTopCompl z.d.decDom.finite_X₀) z.d.decCodom z.d.equiv z.d.eq_equiv).range_eq⟩

end GapUnblockJB2001.Proofs
