import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The path category extension on a single edge.
Regenerate the pin with

    lake exe leanify prepare tests/GapPathFunctorEdgeValues/article.tex --lean tests/GapPathFunctorEdgeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPathFunctorEdgeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPathFunctorEdgeValues "article.tex" "fnv1a64:da8229da87e38220" with GapPathFunctorEdgeValues.vocabulary
