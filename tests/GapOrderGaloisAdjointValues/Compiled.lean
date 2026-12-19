import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The adjunction induced by a Galois connection.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderGaloisAdjointValues/article.tex --lean tests/GapOrderGaloisAdjointValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderGaloisAdjointValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderGaloisAdjointValues "article.tex" "fnv1a64:c5de571212a9bbf9" with GapOrderGaloisAdjointValues.vocabulary
