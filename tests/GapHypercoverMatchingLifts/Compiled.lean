import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A component of the matching lift for a hypercover.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverMatchingLifts/article.tex --lean tests/GapHypercoverMatchingLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverMatchingLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverMatchingLifts "article.tex" "fnv1a64:46223a3209f8d8ee" with GapHypercoverMatchingLifts.vocabulary
