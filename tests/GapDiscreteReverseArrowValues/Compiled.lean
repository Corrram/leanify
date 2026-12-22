import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A discrete arrow from a reversed equality.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscreteReverseArrowValues/article.tex --lean tests/GapDiscreteReverseArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscreteReverseArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscreteReverseArrowValues "article.tex" "fnv1a64:7910d2ea2755d2c7" with GapDiscreteReverseArrowValues.vocabulary
