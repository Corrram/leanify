import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cartan entries and the opposite Lie basis.
Regenerate the pin with

    lake exe leanify prepare tests/GapLieBasisCoordinates/article.tex --lean tests/GapLieBasisCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLieBasisCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLieBasisCoordinates "article.tex" "fnv1a64:bc5c10ef89d64beb" with GapLieBasisCoordinates.vocabulary
