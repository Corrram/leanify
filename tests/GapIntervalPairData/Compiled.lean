import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Intervals and ordered pairs.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntervalPairData/article.tex --lean tests/GapIntervalPairData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntervalPairData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntervalPairData "article.tex" "fnv1a64:d7cfa66dbe30d57b" with GapIntervalPairData.vocabulary
