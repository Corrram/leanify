import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cardinality alternatives for inhabited sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapCardinalityAlternativesData/article.tex --lean tests/GapCardinalityAlternativesData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCardinalityAlternativesData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCardinalityAlternativesData "article.tex" "fnv1a64:fa39552a34d9a351" with GapCardinalityAlternativesData.vocabulary
