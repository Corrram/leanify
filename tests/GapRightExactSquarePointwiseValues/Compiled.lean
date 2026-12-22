import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise right Kan extensions along an exact square.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightExactSquarePointwiseValues/article.tex --lean tests/GapRightExactSquarePointwiseValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightExactSquarePointwiseValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightExactSquarePointwiseValues "article.tex" "fnv1a64:2778ed69d28ef9b7" with GapRightExactSquarePointwiseValues.vocabulary
