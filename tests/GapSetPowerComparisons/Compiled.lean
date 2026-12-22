import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite powers and connected diagrams of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetPowerComparisons/article.tex --lean tests/GapSetPowerComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetPowerComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetPowerComparisons "article.tex" "fnv1a64:64f4167caa38b030" with GapSetPowerComparisons.vocabulary
