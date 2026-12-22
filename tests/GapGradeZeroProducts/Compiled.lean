import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplication in grade zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradeZeroProducts/article.tex --lean tests/GapGradeZeroProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradeZeroProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradeZeroProducts "article.tex" "fnv1a64:fb6d7a654452d9be" with GapGradeZeroProducts.vocabulary
