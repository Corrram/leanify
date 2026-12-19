import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering points after adjoining bounds.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtremalChoiceMaps/article.tex --lean tests/GapExtremalChoiceMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtremalChoiceMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtremalChoiceMaps "article.tex" "fnv1a64:6cd1b81231a50910" with GapExtremalChoiceMaps.vocabulary
