import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inversion of a specified inner horn inclusion.
Regenerate the pin with

    lake exe leanify prepare tests/GapInnerHornLocalization/article.tex --lean tests/GapInnerHornLocalization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInnerHornLocalization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInnerHornLocalization "article.tex" "fnv1a64:e12f3a12cbf835e6" with GapInnerHornLocalization.vocabulary
