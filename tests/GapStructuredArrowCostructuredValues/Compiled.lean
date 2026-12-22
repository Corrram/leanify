import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Conversion of an opposite structured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredArrowCostructuredValues/article.tex --lean tests/GapStructuredArrowCostructuredValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredArrowCostructuredValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredArrowCostructuredValues "article.tex" "fnv1a64:0bf1afef813f621e" with GapStructuredArrowCostructuredValues.vocabulary
