import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstructing a nested structured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredArrowNestedValues/article.tex --lean tests/GapStructuredArrowNestedValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredArrowNestedValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredArrowNestedValues "article.tex" "fnv1a64:f7370b915ede2f9e" with GapStructuredArrowNestedValues.vocabulary
