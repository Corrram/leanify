import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functions on set representatives.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetRepresentativesData/article.tex --lean tests/GapSetRepresentativesData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetRepresentativesData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetRepresentativesData "article.tex" "fnv1a64:74f6f4b8dbcffbaf" with GapSetRepresentativesData.vocabulary
