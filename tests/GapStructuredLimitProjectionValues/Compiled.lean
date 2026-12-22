import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The structured arrow of a limit presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredLimitProjectionValues/article.tex --lean tests/GapStructuredLimitProjectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredLimitProjectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredLimitProjectionValues "article.tex" "fnv1a64:14bf5fe819c396b4" with GapStructuredLimitProjectionValues.vocabulary
