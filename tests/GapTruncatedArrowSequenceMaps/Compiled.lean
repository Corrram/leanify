import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components after omitting the last arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapTruncatedArrowSequenceMaps/article.tex --lean tests/GapTruncatedArrowSequenceMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTruncatedArrowSequenceMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTruncatedArrowSequenceMaps "article.tex" "fnv1a64:ffd19d82865da176" with GapTruncatedArrowSequenceMaps.vocabulary
