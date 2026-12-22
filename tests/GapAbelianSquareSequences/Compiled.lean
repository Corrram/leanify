import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullbacks and pushouts in abelian categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianSquareSequences/article.tex --lean tests/GapAbelianSquareSequences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianSquareSequences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianSquareSequences "article.tex" "fnv1a64:3eba5f8c013fa900" with GapAbelianSquareSequences.vocabulary
