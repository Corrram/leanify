import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity and composition of initial segments.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialSegmentActions/article.tex --lean tests/GapInitialSegmentActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialSegmentActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialSegmentActions "article.tex" "fnv1a64:186946d7feb173ba" with GapInitialSegmentActions.vocabulary
