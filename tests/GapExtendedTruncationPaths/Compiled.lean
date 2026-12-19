import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality at extended truncation levels.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtendedTruncationPaths/article.tex --lean tests/GapExtendedTruncationPaths/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtendedTruncationPaths.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtendedTruncationPaths "article.tex" "fnv1a64:9a384d4f1a22830a" with GapExtendedTruncationPaths.vocabulary
