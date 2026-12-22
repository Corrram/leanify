import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Curried functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapCurriedFunctionData/article.tex --lean tests/GapCurriedFunctionData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCurriedFunctionData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCurriedFunctionData "article.tex" "fnv1a64:088b1d673c49e801" with GapCurriedFunctionData.vocabulary
