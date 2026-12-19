import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal properties after extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalExtendedForks/article.tex --lean tests/GapUniversalExtendedForks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalExtendedForks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalExtendedForks "article.tex" "fnv1a64:7633672c42472255" with GapUniversalExtendedForks.vocabulary
