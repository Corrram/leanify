import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Proper and surjective initial segments.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialSegmentAlternatives/article.tex --lean tests/GapInitialSegmentAlternatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialSegmentAlternatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialSegmentAlternatives "article.tex" "fnv1a64:e8fb5041ec804ff4" with GapInitialSegmentAlternatives.vocabulary
