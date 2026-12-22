import GapUnblockJB527.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB527.Proofs
open GapUnblockJB527 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  rw [@coe_fourierBasis p.T p.hT]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact Algebra.subset_adjoin (R := ℂ) (s := Set.range (@fourier p.T)) ⟨p.n,rfl⟩⟩

end GapUnblockJB527.Proofs
