import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Presentations of abelian group colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupColimitRelations/article.tex --lean tests/GapGroupColimitRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupColimitRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupColimitRelations "article.tex" "fnv1a64:e8051daa2c4a6670" with GapGroupColimitRelations.vocabulary
