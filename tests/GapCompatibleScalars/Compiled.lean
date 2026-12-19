import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing compatible tensor bases.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompatibleScalars/article.tex --lean tests/GapCompatibleScalars/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompatibleScalars.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompatibleScalars "article.tex" "fnv1a64:be650ad8f3377a67" with GapCompatibleScalars.vocabulary
