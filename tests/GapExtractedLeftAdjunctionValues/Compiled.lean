import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The chosen left adjunction in a bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtractedLeftAdjunctionValues/article.tex --lean tests/GapExtractedLeftAdjunctionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtractedLeftAdjunctionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtractedLeftAdjunctionValues "article.tex" "fnv1a64:34f76850bd3df242" with GapExtractedLeftAdjunctionValues.vocabulary
