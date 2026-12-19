import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Top and bottom in preorders.
Regenerate the pin with

    lake exe leanify prepare tests/GapPreorderExtremalObjects/article.tex --lean tests/GapPreorderExtremalObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPreorderExtremalObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPreorderExtremalObjects "article.tex" "fnv1a64:75c49ddc029aadec" with GapPreorderExtremalObjects.vocabulary
