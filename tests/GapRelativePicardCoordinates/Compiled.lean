import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relative Picard classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelativePicardCoordinates/article.tex --lean tests/GapRelativePicardCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelativePicardCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelativePicardCoordinates "article.tex" "fnv1a64:af5e427d481a0570" with GapRelativePicardCoordinates.vocabulary
