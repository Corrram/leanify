import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component equation for the limit of a bicone.
Regenerate the pin with

    lake exe leanify prepare tests/GapBilimitSummandComparison/article.tex --lean tests/GapBilimitSummandComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBilimitSummandComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBilimitSummandComparison "article.tex" "fnv1a64:41b8b64733158839" with GapBilimitSummandComparison.vocabulary
