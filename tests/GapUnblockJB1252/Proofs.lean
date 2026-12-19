import GapUnblockJB1252.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1252.Proofs
open GapUnblockJB1252 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact Affine.Simplex.sum_mongePointWeightsWithCircumcenter z.n⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  rfl⟩

end GapUnblockJB1252.Proofs
