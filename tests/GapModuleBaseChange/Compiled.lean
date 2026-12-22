import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Linear maps and duals under base change.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleBaseChange/article.tex --lean tests/GapModuleBaseChange/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleBaseChange.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleBaseChange "article.tex" "fnv1a64:552e5c321832730a" with GapModuleBaseChange.vocabulary
