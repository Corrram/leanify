import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition of structured arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredArrowPostcomposition/article.tex --lean tests/GapStructuredArrowPostcomposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredArrowPostcomposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredArrowPostcomposition "article.tex" "fnv1a64:d2578bcf719a84cc" with GapStructuredArrowPostcomposition.vocabulary
