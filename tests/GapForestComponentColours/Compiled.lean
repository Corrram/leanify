import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Colouring a forest from chosen representatives.
Regenerate the pin with

    lake exe leanify prepare tests/GapForestComponentColours/article.tex --lean tests/GapForestComponentColours/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapForestComponentColours.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapForestComponentColours "article.tex" "fnv1a64:1f9224eb38597328" with GapForestComponentColours.vocabulary
