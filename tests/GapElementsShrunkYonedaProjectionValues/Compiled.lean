import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projection from the shrunk Yoneda presentation of elements.
Regenerate the pin with

    lake exe leanify prepare tests/GapElementsShrunkYonedaProjectionValues/article.tex --lean tests/GapElementsShrunkYonedaProjectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapElementsShrunkYonedaProjectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapElementsShrunkYonedaProjectionValues "article.tex" "fnv1a64:c8014219974a26d4" with GapElementsShrunkYonedaProjectionValues.vocabulary
