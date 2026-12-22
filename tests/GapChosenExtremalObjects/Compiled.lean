import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison with chosen objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenExtremalObjects/article.tex --lean tests/GapChosenExtremalObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenExtremalObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenExtremalObjects "article.tex" "fnv1a64:af4666fcadf50c70" with GapChosenExtremalObjects.vocabulary
