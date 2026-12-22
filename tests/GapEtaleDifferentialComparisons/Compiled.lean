import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Differentials and cotangent homology under base change.
Regenerate the pin with

    lake exe leanify prepare tests/GapEtaleDifferentialComparisons/article.tex --lean tests/GapEtaleDifferentialComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEtaleDifferentialComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEtaleDifferentialComparisons "article.tex" "fnv1a64:af323706332f2526" with GapEtaleDifferentialComparisons.vocabulary
