import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit for structured arrows over a comma map.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommaMapEquivalenceUnits/article.tex --lean tests/GapCommaMapEquivalenceUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommaMapEquivalenceUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommaMapEquivalenceUnits "article.tex" "fnv1a64:c33640b069dc4dfc" with GapCommaMapEquivalenceUnits.vocabulary
