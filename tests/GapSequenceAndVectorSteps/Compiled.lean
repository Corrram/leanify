import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Head and tail operations.
Regenerate the pin with

    lake exe leanify prepare tests/GapSequenceAndVectorSteps/article.tex --lean tests/GapSequenceAndVectorSteps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSequenceAndVectorSteps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSequenceAndVectorSteps "article.tex" "fnv1a64:1a52a4f8255f9a1d" with GapSequenceAndVectorSteps.vocabulary
