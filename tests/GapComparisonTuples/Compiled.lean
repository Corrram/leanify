import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing restrictions.
Regenerate the pin with

    lake exe leanify prepare tests/GapComparisonTuples/article.tex --lean tests/GapComparisonTuples/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComparisonTuples.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComparisonTuples "article.tex" "fnv1a64:426ce6b75e3d7464" with GapComparisonTuples.vocabulary
