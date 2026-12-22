import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): From the cyclic resolution to the periodic complex.
Regenerate the pin with

    lake exe leanify prepare tests/GapPeriodicResolutionMaps/article.tex --lean tests/GapPeriodicResolutionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPeriodicResolutionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPeriodicResolutionMaps "article.tex" "fnv1a64:45319aa025749c24" with GapPeriodicResolutionMaps.vocabulary
