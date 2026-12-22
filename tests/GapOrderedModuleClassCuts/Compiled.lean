import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite classes in an ordered module.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedModuleClassCuts/article.tex --lean tests/GapOrderedModuleClassCuts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedModuleClassCuts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedModuleClassCuts "article.tex" "fnv1a64:58d14f54aa43f673" with GapOrderedModuleClassCuts.vocabulary
