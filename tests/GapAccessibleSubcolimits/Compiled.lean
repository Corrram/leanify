import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring through a restricted colimit.
Regenerate the pin with

    lake exe leanify prepare tests/GapAccessibleSubcolimits/article.tex --lean tests/GapAccessibleSubcolimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAccessibleSubcolimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAccessibleSubcolimits "article.tex" "fnv1a64:e4de670369378ee1" with GapAccessibleSubcolimits.vocabulary
