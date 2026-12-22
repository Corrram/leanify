import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting an isomorphism in a chosen fiber.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberIsoProjectionValues/article.tex --lean tests/GapFiberIsoProjectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberIsoProjectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberIsoProjectionValues "article.tex" "fnv1a64:9fda73703a693e74" with GapFiberIsoProjectionValues.vocabulary
