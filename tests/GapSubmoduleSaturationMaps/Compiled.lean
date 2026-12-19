import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Saturations and compatible fraction assignments.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubmoduleSaturationMaps/article.tex --lean tests/GapSubmoduleSaturationMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubmoduleSaturationMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubmoduleSaturationMaps "article.tex" "fnv1a64:3c4eb8fb94c724f7" with GapSubmoduleSaturationMaps.vocabulary
