import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, the tail, batch JC3): derivations by context-free rules, codes of partial recursive functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRulesJC1/article.tex --lean tests/GapRulesJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRulesJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRulesJC1 "article.tex" "fnv1a64:94af4eaf29c6c7f3" with GapRulesJC1.vocabulary
