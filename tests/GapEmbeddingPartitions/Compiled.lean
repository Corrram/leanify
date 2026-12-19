import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mixed and unmixed extensions of a complex embedding.
Regenerate the pin with

    lake exe leanify prepare tests/GapEmbeddingPartitions/article.tex --lean tests/GapEmbeddingPartitions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEmbeddingPartitions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEmbeddingPartitions "article.tex" "fnv1a64:6a34b3854991c8d1" with GapEmbeddingPartitions.vocabulary
