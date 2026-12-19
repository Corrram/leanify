import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting invertible two cells by op.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeTwoCellopValues/article.tex --lean tests/GapOppositeTwoCellopValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeTwoCellopValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeTwoCellopValues "article.tex" "fnv1a64:9c36c91f9c45ebcd" with GapOppositeTwoCellopValues.vocabulary
