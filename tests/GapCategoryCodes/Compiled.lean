import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coding and cardinality.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoryCodes/article.tex --lean tests/GapCategoryCodes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoryCodes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoryCodes "article.tex" "fnv1a64:976e31962ad51a63" with GapCategoryCodes.vocabulary
