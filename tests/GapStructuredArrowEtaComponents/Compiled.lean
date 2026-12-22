import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right component of the canonical reconstruction of a structured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredArrowEtaComponents/article.tex --lean tests/GapStructuredArrowEtaComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredArrowEtaComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredArrowEtaComponents "article.tex" "fnv1a64:3aeee35227c4f3aa" with GapStructuredArrowEtaComponents.vocabulary
