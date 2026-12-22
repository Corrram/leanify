import GapGraphJC4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapGraphJC4.Proofs
open GapGraphJC4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro V E G h F; exact Set.inter_subset_right⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro V E x F; exact rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro V E x y F h W G hG e; subst e; obtain ⟨e, he⟩ := h; exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩

end GapGraphJC4.Proofs
