import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cardinalities in the Dyson transform.
Regenerate the pin with

    lake exe leanify prepare tests/GapDysonTransformSizes/article.tex --lean tests/GapDysonTransformSizes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDysonTransformSizes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDysonTransformSizes "article.tex" "fnv1a64:88e24f4c0f3b7ff1" with GapDysonTransformSizes.vocabulary
