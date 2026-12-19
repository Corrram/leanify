import GapUnblockJB699.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB699.Proofs
open GapUnblockJB699 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  exact exteriorPower.ιMultiDual_apply_ιMulti R z.k z.b z.s (z.b ∘ Set.powersetCard.ofFinEmbEquiv.symm z.s)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ z
  rfl⟩

end GapUnblockJB699.Proofs
