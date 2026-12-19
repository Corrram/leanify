import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of density after a final change of diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseFinalPrecompositionValues/article.tex --lean tests/GapDenseFinalPrecompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseFinalPrecompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseFinalPrecompositionValues "article.tex" "fnv1a64:c7eb3aa1645c6661" with GapDenseFinalPrecompositionValues.vocabulary
