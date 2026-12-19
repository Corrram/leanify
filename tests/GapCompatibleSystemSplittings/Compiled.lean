import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatible splittings on initial intervals.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompatibleSystemSplittings/article.tex --lean tests/GapCompatibleSystemSplittings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompatibleSystemSplittings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompatibleSystemSplittings "article.tex" "fnv1a64:f250c29876ee087a" with GapCompatibleSystemSplittings.vocabulary
