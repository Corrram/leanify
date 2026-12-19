import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The injections of a bicone induced by a colimit.
Regenerate the pin with

    lake exe leanify prepare tests/GapColimitBiconeComparisonMaps/article.tex --lean tests/GapColimitBiconeComparisonMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapColimitBiconeComparisonMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapColimitBiconeComparisonMaps "article.tex" "fnv1a64:1c57046b7299dddc" with GapColimitBiconeComparisonMaps.vocabulary
