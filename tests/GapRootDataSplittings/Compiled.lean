import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Root data, splitting classes and defining relations.
Regenerate the pin with

    lake exe leanify prepare tests/GapRootDataSplittings/article.tex --lean tests/GapRootDataSplittings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRootDataSplittings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRootDataSplittings "article.tex" "fnv1a64:3b8a5b895d1d3ba2" with GapRootDataSplittings.vocabulary
