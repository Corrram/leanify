import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Letter counts and internal machine states.
Regenerate the pin with

    lake exe leanify prepare tests/GapInputAlphabetData/article.tex --lean tests/GapInputAlphabetData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInputAlphabetData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInputAlphabetData "article.tex" "fnv1a64:2154a8d69fb26db4" with GapInputAlphabetData.vocabulary
