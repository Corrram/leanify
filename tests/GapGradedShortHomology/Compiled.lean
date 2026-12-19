import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Graded homology and comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedShortHomology/article.tex --lean tests/GapGradedShortHomology/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedShortHomology.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedShortHomology "article.tex" "fnv1a64:7481292c668c2ae6" with GapGradedShortHomology.vocabulary
