import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fitting components and weight spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapNilpotentActions/article.tex --lean tests/GapNilpotentActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNilpotentActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNilpotentActions "article.tex" "fnv1a64:43d224dbe60ebdc7" with GapNilpotentActions.vocabulary
