import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Differentials and shifted morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapDifferentialObjects/article.tex --lean tests/GapDifferentialObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDifferentialObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDifferentialObjects "article.tex" "fnv1a64:c7ead38808213b4d" with GapDifferentialObjects.vocabulary
