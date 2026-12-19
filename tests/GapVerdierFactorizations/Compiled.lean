import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring through an intersection.
Regenerate the pin with

    lake exe leanify prepare tests/GapVerdierFactorizations/article.tex --lean tests/GapVerdierFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVerdierFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVerdierFactorizations "article.tex" "fnv1a64:eefc279a69d0f96e" with GapVerdierFactorizations.vocabulary
