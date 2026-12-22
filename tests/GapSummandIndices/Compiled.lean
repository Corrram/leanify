import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps and summands.
Regenerate the pin with

    lake exe leanify prepare tests/GapSummandIndices/article.tex --lean tests/GapSummandIndices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSummandIndices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSummandIndices "article.tex" "fnv1a64:099a727c4234e22f" with GapSummandIndices.vocabulary
