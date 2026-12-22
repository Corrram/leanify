import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Translation and division by units.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnitActions/article.tex --lean tests/GapUnitActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnitActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnitActions "article.tex" "fnv1a64:d132ab17039938fa" with GapUnitActions.vocabulary
