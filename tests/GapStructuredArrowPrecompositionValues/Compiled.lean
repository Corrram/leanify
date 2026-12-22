import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Flattening a structured arrow over precomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredArrowPrecompositionValues/article.tex --lean tests/GapStructuredArrowPrecompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredArrowPrecompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredArrowPrecompositionValues "article.tex" "fnv1a64:9142a5170af9a040" with GapStructuredArrowPrecompositionValues.vocabulary
