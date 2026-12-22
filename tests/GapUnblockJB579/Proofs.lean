import GapUnblockJB579.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB579.Proofs
open GapUnblockJB579 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  classical
  exact OrthonormalBasis.span_apply p.hv p.s p.i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  let _ : Fact (Module.finrank ℝ E = p.n+1) := ⟨p.dim⟩
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) p.n p.hv).orthonormal⟩

end GapUnblockJB579.Proofs
