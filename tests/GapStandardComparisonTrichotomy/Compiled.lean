import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Trichotomy of the strict comparison underlying a linear order.
Regenerate the pin with

    lake exe leanify prepare tests/GapStandardComparisonTrichotomy/article.tex --lean tests/GapStandardComparisonTrichotomy/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStandardComparisonTrichotomy.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStandardComparisonTrichotomy "article.tex" "fnv1a64:edbd6b32e1b38739" with GapStandardComparisonTrichotomy.vocabulary
