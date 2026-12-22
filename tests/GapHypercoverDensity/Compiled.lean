import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Density and covering sieves.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverDensity/article.tex --lean tests/GapHypercoverDensity/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverDensity.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverDensity "article.tex" "fnv1a64:5cf69f1f7af72f6e" with GapHypercoverDensity.vocabulary
