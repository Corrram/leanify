import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right component of a structured arrow isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredIsoRightComponents/article.tex --lean tests/GapStructuredIsoRightComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredIsoRightComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredIsoRightComponents "article.tex" "fnv1a64:3d207b4f86f77efd" with GapStructuredIsoRightComponents.vocabulary
