import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functorial copies of small categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallCategoryCopies/article.tex --lean tests/GapSmallCategoryCopies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallCategoryCopies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallCategoryCopies "article.tex" "fnv1a64:8d41e31206d267a8" with GapSmallCategoryCopies.vocabulary
