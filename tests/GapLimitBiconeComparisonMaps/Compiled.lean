import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projections of a bicone induced by a limit.
Regenerate the pin with

    lake exe leanify prepare tests/GapLimitBiconeComparisonMaps/article.tex --lean tests/GapLimitBiconeComparisonMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLimitBiconeComparisonMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLimitBiconeComparisonMaps "article.tex" "fnv1a64:39a853bb7c82aafa" with GapLimitBiconeComparisonMaps.vocabulary
