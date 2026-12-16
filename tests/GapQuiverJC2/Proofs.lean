import GapQuiverJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapQuiverJC2.Proofs
open GapQuiverJC2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro V _ W _ F a b c hc d hd h; subst hc hd; obtain ⟨p⟩ := h; exact ⟨F.mapPath p⟩⟩

end GapQuiverJC2.Proofs
