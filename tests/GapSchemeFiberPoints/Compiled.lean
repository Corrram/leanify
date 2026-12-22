import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The points of a scheme fiber.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeFiberPoints/article.tex --lean tests/GapSchemeFiberPoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeFiberPoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeFiberPoints "article.tex" "fnv1a64:d4717268413047b4" with GapSchemeFiberPoints.vocabulary
