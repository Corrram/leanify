import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending maps from a generic point.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpreadingRationalMaps/article.tex --lean tests/GapSpreadingRationalMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpreadingRationalMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpreadingRationalMaps "article.tex" "fnv1a64:96777d1cf2cea483" with GapSpreadingRationalMaps.vocabulary
