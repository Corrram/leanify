import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Adjoining a vertex and taking opposites.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeConeObjects/article.tex --lean tests/GapOppositeConeObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeConeObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeConeObjects "article.tex" "fnv1a64:6fec80c058d527c8" with GapOppositeConeObjects.vocabulary
