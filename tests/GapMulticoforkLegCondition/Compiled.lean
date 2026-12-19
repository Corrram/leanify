import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two composites at a selected vertex of a multicofork.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulticoforkLegCondition/article.tex --lean tests/GapMulticoforkLegCondition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulticoforkLegCondition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulticoforkLegCondition "article.tex" "fnv1a64:c202215c9bf65268" with GapMulticoforkLegCondition.vocabulary
