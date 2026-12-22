import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ideals and filters.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderIdealPresentations/article.tex --lean tests/GapOrderIdealPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderIdealPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderIdealPresentations "article.tex" "fnv1a64:82a72f7260a61c98" with GapOrderIdealPresentations.vocabulary
