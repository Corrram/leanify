import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Interchanging the two directions of a total complex.
Regenerate the pin with

    lake exe leanify prepare tests/GapTotalComplexSymmetries/article.tex --lean tests/GapTotalComplexSymmetries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTotalComplexSymmetries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTotalComplexSymmetries "article.tex" "fnv1a64:69ce416ece0518ac" with GapTotalComplexSymmetries.vocabulary
