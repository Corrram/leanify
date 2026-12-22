import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the trivial prehypercover.
Regenerate the pin with

    lake exe leanify prepare tests/GapTrivialHypercoverValues/article.tex --lean tests/GapTrivialHypercoverValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTrivialHypercoverValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTrivialHypercoverValues "article.tex" "fnv1a64:09ee9794acb1630a" with GapTrivialHypercoverValues.vocabulary
