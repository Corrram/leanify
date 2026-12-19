import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of covering blocks.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniqueBlockCovers/article.tex --lean tests/GapUniqueBlockCovers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniqueBlockCovers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniqueBlockCovers "article.tex" "fnv1a64:05504c0ece9ad068" with GapUniqueBlockCovers.vocabulary
