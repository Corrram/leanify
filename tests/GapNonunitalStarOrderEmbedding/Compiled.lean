import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting closure under star.
Regenerate the pin with

    lake exe leanify prepare tests/GapNonunitalStarOrderEmbedding/article.tex --lean tests/GapNonunitalStarOrderEmbedding/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNonunitalStarOrderEmbedding.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNonunitalStarOrderEmbedding "article.tex" "fnv1a64:4cd84369ce3d4cb7" with GapNonunitalStarOrderEmbedding.vocabulary
