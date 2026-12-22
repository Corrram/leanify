import GapGraphJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapGraphJC1.Proofs
open GapGraphJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro V E G h; exact h.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro V E G h x y k; exact k.symm⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro V E G h x e k; have := k; exact G.not_isLoopAt e x⟩

end GapGraphJC1.Proofs
