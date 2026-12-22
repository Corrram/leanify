import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transposition to sections over a terminal object.
Regenerate the pin with

    lake exe leanify prepare tests/GapConstantSheafTransposeRecovery/article.tex --lean tests/GapConstantSheafTransposeRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConstantSheafTransposeRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConstantSheafTransposeRecovery "article.tex" "fnv1a64:2a01e1ed06dee2c0" with GapConstantSheafTransposeRecovery.vocabulary
