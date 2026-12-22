import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Galois bases and splitting field maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapKrullBasisAndSplittingMaps/article.tex --lean tests/GapKrullBasisAndSplittingMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKrullBasisAndSplittingMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKrullBasisAndSplittingMaps "article.tex" "fnv1a64:a2f46292d3c4b904" with GapKrullBasisAndSplittingMaps.vocabulary
