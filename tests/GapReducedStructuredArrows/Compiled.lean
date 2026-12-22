import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reducing a nested structured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapReducedStructuredArrows/article.tex --lean tests/GapReducedStructuredArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReducedStructuredArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReducedStructuredArrows "article.tex" "fnv1a64:9b7f90253bc1e564" with GapReducedStructuredArrows.vocabulary
