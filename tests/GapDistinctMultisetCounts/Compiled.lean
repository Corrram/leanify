import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Counting distinct entries.
Regenerate the pin with

    lake exe leanify prepare tests/GapDistinctMultisetCounts/article.tex --lean tests/GapDistinctMultisetCounts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDistinctMultisetCounts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDistinctMultisetCounts "article.tex" "fnv1a64:afccfc848db6ec60" with GapDistinctMultisetCounts.vocabulary
