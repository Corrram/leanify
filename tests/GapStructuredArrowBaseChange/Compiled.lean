import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Structured arrow comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredArrowBaseChange/article.tex --lean tests/GapStructuredArrowBaseChange/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredArrowBaseChange.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredArrowBaseChange "article.tex" "fnv1a64:7061cc5b472ec217" with GapStructuredArrowBaseChange.vocabulary
