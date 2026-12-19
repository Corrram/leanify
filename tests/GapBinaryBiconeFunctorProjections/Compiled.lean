import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left leg of a binary bicone viewed as a bicone.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryBiconeFunctorProjections/article.tex --lean tests/GapBinaryBiconeFunctorProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryBiconeFunctorProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryBiconeFunctorProjections "article.tex" "fnv1a64:53366c098ec90266" with GapBinaryBiconeFunctorProjections.vocabulary
