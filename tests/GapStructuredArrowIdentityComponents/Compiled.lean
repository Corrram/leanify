import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity comparison for structured arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredArrowIdentityComponents/article.tex --lean tests/GapStructuredArrowIdentityComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredArrowIdentityComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredArrowIdentityComponents "article.tex" "fnv1a64:913e2352e33ca02b" with GapStructuredArrowIdentityComponents.vocabulary
