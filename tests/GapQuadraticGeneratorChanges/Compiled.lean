import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing a quadratic generator.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuadraticGeneratorChanges/article.tex --lean tests/GapQuadraticGeneratorChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuadraticGeneratorChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuadraticGeneratorChanges "article.tex" "fnv1a64:869dbc203d5a6f94" with GapQuadraticGeneratorChanges.vocabulary
