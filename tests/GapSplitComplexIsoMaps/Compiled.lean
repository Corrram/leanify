import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting splittings.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplitComplexIsoMaps/article.tex --lean tests/GapSplitComplexIsoMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplitComplexIsoMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplitComplexIsoMaps "article.tex" "fnv1a64:3a107d79d59acd52" with GapSplitComplexIsoMaps.vocabulary
