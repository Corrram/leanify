import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two boundary maps of a hypercover agree over the base.
Regenerate the pin with

    lake exe leanify prepare tests/GapOneHypercoverOverlap/article.tex --lean tests/GapOneHypercoverOverlap/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOneHypercoverOverlap.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOneHypercoverOverlap "article.tex" "fnv1a64:71e8ee6096141388" with GapOneHypercoverOverlap.vocabulary
