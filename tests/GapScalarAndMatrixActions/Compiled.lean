import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Actions on scalars and entries.
Regenerate the pin with

    lake exe leanify prepare tests/GapScalarAndMatrixActions/article.tex --lean tests/GapScalarAndMatrixActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapScalarAndMatrixActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapScalarAndMatrixActions "article.tex" "fnv1a64:70a84be4c3ee43fa" with GapScalarAndMatrixActions.vocabulary
