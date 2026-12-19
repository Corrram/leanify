import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a consecutive string of composable arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapComposableArrowSubstrings/article.tex --lean tests/GapComposableArrowSubstrings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComposableArrowSubstrings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComposableArrowSubstrings "article.tex" "fnv1a64:eafd6ad60a232b5c" with GapComposableArrowSubstrings.vocabulary
