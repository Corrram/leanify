import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite sums in arithmetic and directed unions.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresburgerSums/article.tex --lean tests/GapPresburgerSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresburgerSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresburgerSums "article.tex" "fnv1a64:3281cbcb5d2f40e8" with GapPresburgerSums.vocabulary
