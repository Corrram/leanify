import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit equation for a monad morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonadUnitMap/article.tex --lean tests/GapMonadUnitMap/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonadUnitMap.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonadUnitMap "article.tex" "fnv1a64:345cf12b78341f3d" with GapMonadUnitMap.vocabulary
