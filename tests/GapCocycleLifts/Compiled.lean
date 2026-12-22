import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cocycles from a short exact sequence.
Regenerate the pin with

    lake exe leanify prepare tests/GapCocycleLifts/article.tex --lean tests/GapCocycleLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCocycleLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCocycleLifts "article.tex" "fnv1a64:ef06399ec95f7fbc" with GapCocycleLifts.vocabulary
