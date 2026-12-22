import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left projection of a pulled back cover.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftCoverPullbackValues/article.tex --lean tests/GapLeftCoverPullbackValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftCoverPullbackValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftCoverPullbackValues "article.tex" "fnv1a64:d0060ed9b46f4d53" with GapLeftCoverPullbackValues.vocabulary
