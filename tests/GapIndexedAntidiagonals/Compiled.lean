import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Antidiagonals and ordered pairs.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexedAntidiagonals/article.tex --lean tests/GapIndexedAntidiagonals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexedAntidiagonals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexedAntidiagonals "article.tex" "fnv1a64:d103595124f469aa" with GapIndexedAntidiagonals.vocabulary
