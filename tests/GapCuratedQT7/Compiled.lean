import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): the types of topology, geometry, analysis and measure theory that the curated rows of Mathlib need (agent QT, batch QT1)
Regenerate the pin with

    lake exe leanify prepare tests/GapCuratedQT7/article.tex --lean tests/GapCuratedQT7/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCuratedQT7.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCuratedQT7 "article.tex" "fnv1a64:4663052b97861083" with GapCuratedQT7.vocabulary
