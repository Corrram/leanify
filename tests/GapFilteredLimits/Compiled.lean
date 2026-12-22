import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Omega limits of families of maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredLimits/article.tex --lean tests/GapFilteredLimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredLimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredLimits "article.tex" "fnv1a64:cea657cd712bbec3" with GapFilteredLimits.vocabulary
