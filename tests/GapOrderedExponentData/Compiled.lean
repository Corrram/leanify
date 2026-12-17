import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ordered exponents.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedExponentData/article.tex --lean tests/GapOrderedExponentData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedExponentData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedExponentData "article.tex" "fnv1a64:eca23b0881e1dbd6" with GapOrderedExponentData.vocabulary
