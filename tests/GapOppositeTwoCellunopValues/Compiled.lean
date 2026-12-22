import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting invertible two cells by unop.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeTwoCellunopValues/article.tex --lean tests/GapOppositeTwoCellunopValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeTwoCellunopValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeTwoCellunopValues "article.tex" "fnv1a64:c179526cb5264247" with GapOppositeTwoCellunopValues.vocabulary
