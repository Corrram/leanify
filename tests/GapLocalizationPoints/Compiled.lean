import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maximal ideals and inverted denominators.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationPoints/article.tex --lean tests/GapLocalizationPoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationPoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationPoints "article.tex" "fnv1a64:45f125e612f01446" with GapLocalizationPoints.vocabulary
