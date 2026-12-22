import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reciprocals away from zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtendedReciprocals/article.tex --lean tests/GapExtendedReciprocals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtendedReciprocals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtendedReciprocals "article.tex" "fnv1a64:c481c9819e174dbd" with GapExtendedReciprocals.vocabulary
