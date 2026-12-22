import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inversion of the induced map on limits after localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLimitMapLocalization/article.tex --lean tests/GapLimitMapLocalization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLimitMapLocalization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLimitMapLocalization "article.tex" "fnv1a64:87bd694d3cbd0b55" with GapLimitMapLocalization.vocabulary
