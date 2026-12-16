import GapPartialJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapPartialJC2.Proofs
open GapPartialJC2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X Y f A hA R hR x y h; exact (hA x).2 (Part.dom_iff_mem.2 ⟨y, (hR x y).1 h⟩)⟩

end GapPartialJC2.Proofs
