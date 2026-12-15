import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that the curated rows of Mathlib need (agent QT, batch QT1)
Regenerate the pin with

    lake exe leanify prepare tests/GapCuratedQT11/article.tex --lean tests/GapCuratedQT11/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCuratedQT11.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCuratedQT11 "article.tex" "fnv1a64:e7a4a41f7625d496" with GapCuratedQT11.vocabulary
