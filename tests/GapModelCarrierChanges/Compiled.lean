import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying sets of bundled models.
Regenerate the pin with

    lake exe leanify prepare tests/GapModelCarrierChanges/article.tex --lean tests/GapModelCarrierChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModelCarrierChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModelCarrierChanges "article.tex" "fnv1a64:5e67e2df00a0fda7" with GapModelCarrierChanges.vocabulary
