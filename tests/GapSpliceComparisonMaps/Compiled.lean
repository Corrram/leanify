import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps between spliced complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpliceComparisonMaps/article.tex --lean tests/GapSpliceComparisonMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpliceComparisonMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpliceComparisonMaps "article.tex" "fnv1a64:46e2d8e8e8c47cb3" with GapSpliceComparisonMaps.vocabulary
