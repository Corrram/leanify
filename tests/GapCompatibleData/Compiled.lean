import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatible topologies and Cauchy filters.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompatibleData/article.tex --lean tests/GapCompatibleData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompatibleData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompatibleData "article.tex" "fnv1a64:547d63832a8e6cf8" with GapCompatibleData.vocabulary
