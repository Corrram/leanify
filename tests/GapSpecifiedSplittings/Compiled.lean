import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Specified inverses and image lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpecifiedSplittings/article.tex --lean tests/GapSpecifiedSplittings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpecifiedSplittings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpecifiedSplittings "article.tex" "fnv1a64:699d047c6933480c" with GapSpecifiedSplittings.vocabulary
