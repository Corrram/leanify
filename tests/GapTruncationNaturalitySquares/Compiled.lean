import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of truncation maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapTruncationNaturalitySquares/article.tex --lean tests/GapTruncationNaturalitySquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTruncationNaturalitySquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTruncationNaturalitySquares "article.tex" "fnv1a64:2ffbd940fe2bd73e" with GapTruncationNaturalitySquares.vocabulary
