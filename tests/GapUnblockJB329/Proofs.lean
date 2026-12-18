import GapUnblockJB329.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB329.Proofs
open GapUnblockJB329 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact ⟨p.2,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f
  let := f.1.field
  let := f.1.size
  let := f.1.finite
  change f.2 ∈ LinearMap.range (MvPolynomial.evalᵢ f.1.σ f.1.K)
  rw [MvPolynomial.range_evalᵢ]
  exact Submodule.mem_top⟩

end GapUnblockJB329.Proofs
