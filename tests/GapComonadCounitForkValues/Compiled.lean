import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The arrow of the counit fork.
Regenerate the pin with

    lake exe leanify prepare tests/GapComonadCounitForkValues/article.tex --lean tests/GapComonadCounitForkValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComonadCounitForkValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComonadCounitForkValues "article.tex" "fnv1a64:d787320d8e5cf7ca" with GapComonadCounitForkValues.vocabulary
