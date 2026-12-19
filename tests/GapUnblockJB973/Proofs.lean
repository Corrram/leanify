import GapUnblockJB973.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB973.Proofs
open GapUnblockJB973 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact ((SSet.skAdj z.n).homEquiv _ z.Y).apply_symm_apply _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact (SSet.Truncated.sk.fullyFaithful z.n).preimage_map _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  exact (SSet.Truncated.cosk.fullyFaithful z.n).preimage_map _⟩

end GapUnblockJB973.Proofs
