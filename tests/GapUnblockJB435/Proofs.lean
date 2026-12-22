import GapUnblockJB435.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB435.Proofs
open GapUnblockJB435 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ p
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ p
  constructor
  · intro h y
    obtain ⟨⟨j,x⟩,hx⟩ := h y
    exact ⟨j,x,hx⟩
  · intro h y
    obtain ⟨j,x,hx⟩ := h y
    exact ⟨⟨j,x⟩,hx⟩⟩

end GapUnblockJB435.Proofs
