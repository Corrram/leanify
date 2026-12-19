import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Faithfulness of the chosen embedding of types into the next universe.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniverseEmbeddingFaithfulness/article.tex --lean tests/GapUniverseEmbeddingFaithfulness/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniverseEmbeddingFaithfulness.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniverseEmbeddingFaithfulness "article.tex" "fnv1a64:a288dba8b49735d7" with GapUniverseEmbeddingFaithfulness.vocabulary
