import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comonoid isomorphisms built from the two structure laws.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalComonoidComparisonMaps/article.tex --lean tests/GapInternalComonoidComparisonMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalComonoidComparisonMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalComonoidComparisonMaps "article.tex" "fnv1a64:3ce7ab0b269f9c21" with GapInternalComonoidComparisonMaps.vocabulary
