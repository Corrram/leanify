import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Graph copies and line graphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapCopyLineGraphs/article.tex --lean tests/GapCopyLineGraphs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCopyLineGraphs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCopyLineGraphs "article.tex" "fnv1a64:827851b0ed844fff" with GapCopyLineGraphs.vocabulary
