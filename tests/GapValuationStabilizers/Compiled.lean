import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Decomposition and inertia at a valuation ring.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuationStabilizers/article.tex --lean tests/GapValuationStabilizers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuationStabilizers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuationStabilizers "article.tex" "fnv1a64:d1b77e678710d842" with GapValuationStabilizers.vocabulary
