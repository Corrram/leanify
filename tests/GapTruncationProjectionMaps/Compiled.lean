import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection across complementary truncations.
Regenerate the pin with

    lake exe leanify prepare tests/GapTruncationProjectionMaps/article.tex --lean tests/GapTruncationProjectionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTruncationProjectionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTruncationProjectionMaps "article.tex" "fnv1a64:0d3b8c7105e4f2c1" with GapTruncationProjectionMaps.vocabulary
