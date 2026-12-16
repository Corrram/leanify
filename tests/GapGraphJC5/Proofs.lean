import GapGraphJC5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapGraphJC5.Proofs
open GapGraphJC5 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro V E A; exact ⟨fun e x h => h⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro V E W G h f; show f '' G.vertexSet = _; rw [h.1]; exact Set.image_univ⟩

end GapGraphJC5.Proofs
