import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Conormal retractions and algebra sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapConormalRetractionEquivalences/article.tex --lean tests/GapConormalRetractionEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConormalRetractionEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConormalRetractionEquivalences "article.tex" "fnv1a64:cddb794fbf7874c2" with GapConormalRetractionEquivalences.vocabulary
