import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplication and comultiplication.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalOperations/article.tex --lean tests/GapInternalOperations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalOperations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalOperations "article.tex" "fnv1a64:1636efec9944d3e6" with GapInternalOperations.vocabulary
