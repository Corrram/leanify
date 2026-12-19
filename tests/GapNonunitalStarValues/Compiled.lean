import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images of adjoints.
Regenerate the pin with

    lake exe leanify prepare tests/GapNonunitalStarValues/article.tex --lean tests/GapNonunitalStarValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNonunitalStarValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNonunitalStarValues "article.tex" "fnv1a64:b6fd62d2652358ea" with GapNonunitalStarValues.vocabulary
