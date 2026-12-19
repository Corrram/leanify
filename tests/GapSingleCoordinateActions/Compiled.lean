import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Concentrating a vector at one coordinate.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingleCoordinateActions/article.tex --lean tests/GapSingleCoordinateActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingleCoordinateActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingleCoordinateActions "article.tex" "fnv1a64:2ab74fb0cf05ee7c" with GapSingleCoordinateActions.vocabulary
