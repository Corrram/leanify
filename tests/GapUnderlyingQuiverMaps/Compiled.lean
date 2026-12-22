import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Determining functors on quivers.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnderlyingQuiverMaps/article.tex --lean tests/GapUnderlyingQuiverMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnderlyingQuiverMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnderlyingQuiverMaps "article.tex" "fnv1a64:69f5d0c22bf0d8b3" with GapUnderlyingQuiverMaps.vocabulary
