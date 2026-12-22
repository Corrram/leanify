import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The intermediate arrow of a composite cover.
Regenerate the pin with

    lake exe leanify prepare tests/GapBoundCoverMiddleArrowValues/article.tex --lean tests/GapBoundCoverMiddleArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBoundCoverMiddleArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBoundCoverMiddleArrowValues "article.tex" "fnv1a64:a9ad7c4a677fcde4" with GapBoundCoverMiddleArrowValues.vocabulary
