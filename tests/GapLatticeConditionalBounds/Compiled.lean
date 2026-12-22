import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Conditional bounds.
Regenerate the pin with

    lake exe leanify prepare tests/GapLatticeConditionalBounds/article.tex --lean tests/GapLatticeConditionalBounds/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLatticeConditionalBounds.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLatticeConditionalBounds "article.tex" "fnv1a64:4d44e0ed879fee0f" with GapLatticeConditionalBounds.vocabulary
