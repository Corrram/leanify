import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ranks and complete enumerations.
Regenerate the pin with

    lake exe leanify prepare tests/GapListRankMaps/article.tex --lean tests/GapListRankMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapListRankMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapListRankMaps "article.tex" "fnv1a64:39766e8dae03d13b" with GapListRankMaps.vocabulary
