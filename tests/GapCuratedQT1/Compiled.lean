import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that the curated rows of Mathlib need (agent QT, batch QT1)
Regenerate the pin with

    lake exe leanify prepare tests/GapCuratedQT1/article.tex --lean tests/GapCuratedQT1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCuratedQT1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCuratedQT1 "article.tex" "fnv1a64:e03c3337672f8d46" with GapCuratedQT1.vocabulary
