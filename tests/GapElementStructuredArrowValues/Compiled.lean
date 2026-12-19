import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The element of the corresponding structured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapElementStructuredArrowValues/article.tex --lean tests/GapElementStructuredArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapElementStructuredArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapElementStructuredArrowValues "article.tex" "fnv1a64:5bfae8a2263a076a" with GapElementStructuredArrowValues.vocabulary
