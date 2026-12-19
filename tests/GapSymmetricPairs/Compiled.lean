import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Diagonal and restricted unordered pairs.
Regenerate the pin with

    lake exe leanify prepare tests/GapSymmetricPairs/article.tex --lean tests/GapSymmetricPairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSymmetricPairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSymmetricPairs "article.tex" "fnv1a64:7d03d881caa66064" with GapSymmetricPairs.vocabulary
