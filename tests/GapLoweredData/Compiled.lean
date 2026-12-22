import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Encoding range.
Regenerate the pin with

    lake exe leanify prepare tests/GapLoweredData/article.tex --lean tests/GapLoweredData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLoweredData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLoweredData "article.tex" "fnv1a64:96fb4e295a6db3ce" with GapLoweredData.vocabulary
