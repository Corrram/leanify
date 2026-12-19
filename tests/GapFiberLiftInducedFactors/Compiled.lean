import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring a lift through a cartesian arrow in a chosen fiber.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberLiftInducedFactors/article.tex --lean tests/GapFiberLiftInducedFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberLiftInducedFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberLiftInducedFactors "article.tex" "fnv1a64:0f1b5c949c0e3184" with GapFiberLiftInducedFactors.vocabulary
