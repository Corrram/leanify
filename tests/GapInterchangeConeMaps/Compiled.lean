import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The interchange map respects projections.
Regenerate the pin with

    lake exe leanify prepare tests/GapInterchangeConeMaps/article.tex --lean tests/GapInterchangeConeMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInterchangeConeMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInterchangeConeMaps "article.tex" "fnv1a64:0e2d320970f0518c" with GapInterchangeConeMaps.vocabulary
