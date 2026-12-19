import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps between tridents.
Regenerate the pin with

    lake exe leanify prepare tests/GapTridentMapComparisons/article.tex --lean tests/GapTridentMapComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTridentMapComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTridentMapComparisons "article.tex" "fnv1a64:f4821ad9fb7306b4" with GapTridentMapComparisons.vocabulary
