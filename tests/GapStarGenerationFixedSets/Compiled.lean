import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fixed sets under star generation.
Regenerate the pin with

    lake exe leanify prepare tests/GapStarGenerationFixedSets/article.tex --lean tests/GapStarGenerationFixedSets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStarGenerationFixedSets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStarGenerationFixedSets "article.tex" "fnv1a64:33aa75d868b55ab5" with GapStarGenerationFixedSets.vocabulary
