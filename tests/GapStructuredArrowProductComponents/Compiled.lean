import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The product equivalence for structured arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredArrowProductComponents/article.tex --lean tests/GapStructuredArrowProductComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredArrowProductComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredArrowProductComponents "article.tex" "fnv1a64:34ec8b84a7e24482" with GapStructuredArrowProductComponents.vocabulary
