import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Linear functors between module categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleFunctorStructures/article.tex --lean tests/GapModuleFunctorStructures/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleFunctorStructures.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleFunctorStructures "article.tex" "fnv1a64:111c1cf4be7d6962" with GapModuleFunctorStructures.vocabulary
