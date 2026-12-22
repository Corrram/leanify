import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of context-free rules.
Regenerate the pin with

    lake exe leanify prepare tests/GapRuleComponentsData/article.tex --lean tests/GapRuleComponentsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRuleComponentsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRuleComponentsData "article.tex" "fnv1a64:701f2227979eb700" with GapRuleComponentsData.vocabulary
