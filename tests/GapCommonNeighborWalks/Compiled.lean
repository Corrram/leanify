import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two-step walks and induced graphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommonNeighborWalks/article.tex --lean tests/GapCommonNeighborWalks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommonNeighborWalks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommonNeighborWalks "article.tex" "fnv1a64:221938fc317f498f" with GapCommonNeighborWalks.vocabulary
