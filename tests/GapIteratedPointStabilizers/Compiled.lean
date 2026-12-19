import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise stabilizers of unions.
Regenerate the pin with

    lake exe leanify prepare tests/GapIteratedPointStabilizers/article.tex --lean tests/GapIteratedPointStabilizers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIteratedPointStabilizers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIteratedPointStabilizers "article.tex" "fnv1a64:c8cd3ef8e078c434" with GapIteratedPointStabilizers.vocabulary
