import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projections on overlaps of fiber products.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberProductOverlapMaps/article.tex --lean tests/GapFiberProductOverlapMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberProductOverlapMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberProductOverlapMaps "article.tex" "fnv1a64:7a96ae11c41e4063" with GapFiberProductOverlapMaps.vocabulary
