import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Right homology of boundaries.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightBoundaryVanishing/article.tex --lean tests/GapRightBoundaryVanishing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightBoundaryVanishing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightBoundaryVanishing "article.tex" "fnv1a64:497e8e1aac46e9e9" with GapRightBoundaryVanishing.vocabulary
