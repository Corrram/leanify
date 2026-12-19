import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical comparison for a comonoid preserves its underlying object.
Regenerate the pin with

    lake exe leanify prepare tests/GapCartesianComonoidComparisonValues/article.tex --lean tests/GapCartesianComonoidComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCartesianComonoidComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCartesianComonoidComparisonValues "article.tex" "fnv1a64:c4c6eeef8bca0f26" with GapCartesianComonoidComparisonValues.vocabulary
