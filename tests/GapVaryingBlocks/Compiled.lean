import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Block diagonals with varying sizes.
Regenerate the pin with

    lake exe leanify prepare tests/GapVaryingBlocks/article.tex --lean tests/GapVaryingBlocks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVaryingBlocks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVaryingBlocks "article.tex" "fnv1a64:5a4c69530ea10a78" with GapVaryingBlocks.vocabulary
