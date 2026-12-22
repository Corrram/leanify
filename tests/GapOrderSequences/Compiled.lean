import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplication and quotients by ideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderSequences/article.tex --lean tests/GapOrderSequences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderSequences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderSequences "article.tex" "fnv1a64:1c34d3b1ff566f49" with GapOrderSequences.vocabulary
