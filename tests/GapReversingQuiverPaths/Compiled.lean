import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversing arrows and paths.
Regenerate the pin with

    lake exe leanify prepare tests/GapReversingQuiverPaths/article.tex --lean tests/GapReversingQuiverPaths/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReversingQuiverPaths.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReversingQuiverPaths "article.tex" "fnv1a64:28a877115927175f" with GapReversingQuiverPaths.vocabulary
