import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a vertical composite of lax transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapComposedLaxComponents/article.tex --lean tests/GapComposedLaxComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComposedLaxComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComposedLaxComponents "article.tex" "fnv1a64:b9612e5ddb676cdc" with GapComposedLaxComponents.vocabulary
