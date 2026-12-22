import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinates on the Hahn base domain.
Regenerate the pin with

    lake exe leanify prepare tests/GapHahnBaseCoefficients/article.tex --lean tests/GapHahnBaseCoefficients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHahnBaseCoefficients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHahnBaseCoefficients "article.tex" "fnv1a64:5febb4a8e87fe428" with GapHahnBaseCoefficients.vocabulary
