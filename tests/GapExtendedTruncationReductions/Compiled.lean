import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extended integer truncations.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtendedTruncationReductions/article.tex --lean tests/GapExtendedTruncationReductions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtendedTruncationReductions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtendedTruncationReductions "article.tex" "fnv1a64:9b97731c053f91e3" with GapExtendedTruncationReductions.vocabulary
