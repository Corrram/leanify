import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Refining a representative in a fiber.
Regenerate the pin with

    lake exe leanify prepare tests/GapCofilteredPointTransitions/article.tex --lean tests/GapCofilteredPointTransitions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCofilteredPointTransitions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCofilteredPointTransitions "article.tex" "fnv1a64:97f02ce3558986e1" with GapCofilteredPointTransitions.vocabulary
