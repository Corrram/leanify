import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Chosen fibers and their inclusions.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenFibers/article.tex --lean tests/GapChosenFibers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenFibers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenFibers "article.tex" "fnv1a64:75f44d9cf1dcca7f" with GapChosenFibers.vocabulary
