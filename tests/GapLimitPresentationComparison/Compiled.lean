import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison for a limit presentation by objects satisfying a given property.
Regenerate the pin with

    lake exe leanify prepare tests/GapLimitPresentationComparison/article.tex --lean tests/GapLimitPresentationComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLimitPresentationComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLimitPresentationComparison "article.tex" "fnv1a64:20ee300ebbc35e3a" with GapLimitPresentationComparison.vocabulary
