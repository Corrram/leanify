import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functorial arrow categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredArrowCategories/article.tex --lean tests/GapStructuredArrowCategories/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredArrowCategories.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredArrowCategories "article.tex" "fnv1a64:6f23f4f08b00e04f" with GapStructuredArrowCategories.vocabulary
