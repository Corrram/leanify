import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Related pairs and converse relations.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelatedPairsData/article.tex --lean tests/GapRelatedPairsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelatedPairsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelatedPairsData "article.tex" "fnv1a64:99272e8a4acd36d2" with GapRelatedPairsData.vocabulary
