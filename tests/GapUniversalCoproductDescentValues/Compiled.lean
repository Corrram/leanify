import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent for a covering family and its universal coproduct.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalCoproductDescentValues/article.tex --lean tests/GapUniversalCoproductDescentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalCoproductDescentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalCoproductDescentValues "article.tex" "fnv1a64:3a968eba158620d5" with GapUniversalCoproductDescentValues.vocabulary
