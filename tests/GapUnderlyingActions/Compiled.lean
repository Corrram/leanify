import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying arrows and cancellation.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnderlyingActions/article.tex --lean tests/GapUnderlyingActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnderlyingActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnderlyingActions "article.tex" "fnv1a64:02a1aff7470632b6" with GapUnderlyingActions.vocabulary
