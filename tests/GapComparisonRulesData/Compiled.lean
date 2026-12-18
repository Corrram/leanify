import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison rules and their reducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapComparisonRulesData/article.tex --lean tests/GapComparisonRulesData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComparisonRulesData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComparisonRulesData "article.tex" "fnv1a64:beca0127c01c1029" with GapComparisonRulesData.vocabulary
