import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Single terms and their coordinates.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidCoefficientEmbeddings/article.tex --lean tests/GapMonoidCoefficientEmbeddings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidCoefficientEmbeddings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidCoefficientEmbeddings "article.tex" "fnv1a64:819347e4a164838a" with GapMonoidCoefficientEmbeddings.vocabulary
