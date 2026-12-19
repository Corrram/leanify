import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extension classes and exact adjoints.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtAdjunctions/article.tex --lean tests/GapExtAdjunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtAdjunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtAdjunctions "article.tex" "fnv1a64:6ba230857a9ab466" with GapExtAdjunctions.vocabulary
