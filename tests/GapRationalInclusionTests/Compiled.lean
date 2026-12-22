import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Nonnegative rational inclusion.
Regenerate the pin with

    lake exe leanify prepare tests/GapRationalInclusionTests/article.tex --lean tests/GapRationalInclusionTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRationalInclusionTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRationalInclusionTests "article.tex" "fnv1a64:ba2d4ff8ede87cda" with GapRationalInclusionTests.vocabulary
