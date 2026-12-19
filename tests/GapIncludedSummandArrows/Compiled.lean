import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A map into one summand.
Regenerate the pin with

    lake exe leanify prepare tests/GapIncludedSummandArrows/article.tex --lean tests/GapIncludedSummandArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIncludedSummandArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIncludedSummandArrows "article.tex" "fnv1a64:b18a1c96358b431b" with GapIncludedSummandArrows.vocabulary
