import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects survive hom shrinking.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomShrinkingValues/article.tex --lean tests/GapHomShrinkingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomShrinkingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomShrinkingValues "article.tex" "fnv1a64:5cb98fed81fbec5c" with GapHomShrinkingValues.vocabulary
