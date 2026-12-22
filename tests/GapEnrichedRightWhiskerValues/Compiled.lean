import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition of enriched transformations on underlying functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedRightWhiskerValues/article.tex --lean tests/GapEnrichedRightWhiskerValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedRightWhiskerValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedRightWhiskerValues "article.tex" "fnv1a64:f56dd5bf85ffc068" with GapEnrichedRightWhiskerValues.vocabulary
