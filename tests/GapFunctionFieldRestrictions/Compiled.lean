import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Regular functions in the function field.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctionFieldRestrictions/article.tex --lean tests/GapFunctionFieldRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctionFieldRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctionFieldRestrictions "article.tex" "fnv1a64:76def826135cddb6" with GapFunctionFieldRestrictions.vocabulary
