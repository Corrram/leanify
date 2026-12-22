import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison maps of cones and cocones.
Regenerate the pin with

    lake exe leanify prepare tests/GapFanComparisons/article.tex --lean tests/GapFanComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFanComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFanComparisons "article.tex" "fnv1a64:16c9b8a5eb8a2d55" with GapFanComparisons.vocabulary
