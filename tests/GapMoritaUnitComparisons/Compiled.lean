import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Units of equivalences of module categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapMoritaUnitComparisons/article.tex --lean tests/GapMoritaUnitComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMoritaUnitComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMoritaUnitComparisons "article.tex" "fnv1a64:c65ebf00e610a0fe" with GapMoritaUnitComparisons.vocabulary
