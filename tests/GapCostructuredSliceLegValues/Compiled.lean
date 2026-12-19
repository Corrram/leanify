import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying slice arrow under the costructured equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredSliceLegValues/article.tex --lean tests/GapCostructuredSliceLegValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredSliceLegValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredSliceLegValues "article.tex" "fnv1a64:d48df09a66f8722c" with GapCostructuredSliceLegValues.vocabulary
