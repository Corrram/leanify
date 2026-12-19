import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Segments of transfinite compositions.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransfiniteSegments/article.tex --lean tests/GapTransfiniteSegments/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransfiniteSegments.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransfiniteSegments "article.tex" "fnv1a64:b093701a32c6ed04" with GapTransfiniteSegments.vocabulary
