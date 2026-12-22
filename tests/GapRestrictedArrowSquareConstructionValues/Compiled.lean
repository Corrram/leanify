import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A square in a restricted arrow category.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedArrowSquareConstructionValues/article.tex --lean tests/GapRestrictedArrowSquareConstructionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedArrowSquareConstructionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedArrowSquareConstructionValues "article.tex" "fnv1a64:2b21b45b35784d5b" with GapRestrictedArrowSquareConstructionValues.vocabulary
