import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting maps to a higher universe.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniverseLiftGeneralMaps/article.tex --lean tests/GapUniverseLiftGeneralMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniverseLiftGeneralMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniverseLiftGeneralMaps "article.tex" "fnv1a64:f7e8c71c0fad3b36" with GapUniverseLiftGeneralMaps.vocabulary
