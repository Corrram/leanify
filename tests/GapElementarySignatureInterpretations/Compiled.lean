import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Graph, order and arithmetic symbols.
Regenerate the pin with

    lake exe leanify prepare tests/GapElementarySignatureInterpretations/article.tex --lean tests/GapElementarySignatureInterpretations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapElementarySignatureInterpretations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapElementarySignatureInterpretations "article.tex" "fnv1a64:8553131284592f01" with GapElementarySignatureInterpretations.vocabulary
