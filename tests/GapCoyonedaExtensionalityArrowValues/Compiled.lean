import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward map in co-Yoneda extensionality.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoyonedaExtensionalityArrowValues/article.tex --lean tests/GapCoyonedaExtensionalityArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoyonedaExtensionalityArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoyonedaExtensionalityArrowValues "article.tex" "fnv1a64:2902cde5749130a7" with GapCoyonedaExtensionalityArrowValues.vocabulary
