import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing homogeneous denominators.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomogeneousLocalizationMaps/article.tex --lean tests/GapHomogeneousLocalizationMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomogeneousLocalizationMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomogeneousLocalizationMaps "article.tex" "fnv1a64:c601a8be9fad141d" with GapHomogeneousLocalizationMaps.vocabulary
