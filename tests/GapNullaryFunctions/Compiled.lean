import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating functions without arguments.
Regenerate the pin with

    lake exe leanify prepare tests/GapNullaryFunctions/article.tex --lean tests/GapNullaryFunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNullaryFunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNullaryFunctions "article.tex" "fnv1a64:88fabf1b1fb75579" with GapNullaryFunctions.vocabulary
