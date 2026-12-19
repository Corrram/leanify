import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Trace duals and embedding matrices.
Regenerate the pin with

    lake exe leanify prepare tests/GapTraceCoordinates/article.tex --lean tests/GapTraceCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTraceCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTraceCoordinates "article.tex" "fnv1a64:dd7f4b84005221e6" with GapTraceCoordinates.vocabulary
