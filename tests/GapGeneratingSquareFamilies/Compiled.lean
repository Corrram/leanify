import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reindexing the generators by squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeneratingSquareFamilies/article.tex --lean tests/GapGeneratingSquareFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeneratingSquareFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeneratingSquareFamilies "article.tex" "fnv1a64:dbab1af2da8086c5" with GapGeneratingSquareFamilies.vocabulary
