import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying data of the hypercover cylinder comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapCylinderHypercoverUnderlyingValues/article.tex --lean tests/GapCylinderHypercoverUnderlyingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCylinderHypercoverUnderlyingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCylinderHypercoverUnderlyingValues "article.tex" "fnv1a64:194921fa791af0f6" with GapCylinderHypercoverUnderlyingValues.vocabulary
