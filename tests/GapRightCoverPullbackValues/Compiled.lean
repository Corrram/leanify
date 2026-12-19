import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right projection of a pulled back cover.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightCoverPullbackValues/article.tex --lean tests/GapRightCoverPullbackValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightCoverPullbackValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightCoverPullbackValues "article.tex" "fnv1a64:3face868e5b5130f" with GapRightCoverPullbackValues.vocabulary
