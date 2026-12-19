import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Class number one for function fields.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctionFieldClassNumbers/article.tex --lean tests/GapFunctionFieldClassNumbers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctionFieldClassNumbers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctionFieldClassNumbers "article.tex" "fnv1a64:3eb09b847cb530d4" with GapFunctionFieldClassNumbers.vocabulary
