import GapUnblockJB138.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB138.Proofs
open GapUnblockJB138 Leanify.Types
open scoped ComplexOrder

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro v
  exact norm_nonneg v⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro T
  exact T.central⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro T
  exact T.map_cstarMatrix_nonneg'⟩

end GapUnblockJB138.Proofs
