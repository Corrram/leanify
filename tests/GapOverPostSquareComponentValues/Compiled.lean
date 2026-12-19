import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The square of slice postcomposition and forgetful functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapOverPostSquareComponentValues/article.tex --lean tests/GapOverPostSquareComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOverPostSquareComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOverPostSquareComponentValues "article.tex" "fnv1a64:79c85892920b8450" with GapOverPostSquareComponentValues.vocabulary
