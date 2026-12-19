import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Faithfulness of the opposite module embedding.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeModuleEmbeddingFaithfulness/article.tex --lean tests/GapOppositeModuleEmbeddingFaithfulness/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeModuleEmbeddingFaithfulness.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeModuleEmbeddingFaithfulness "article.tex" "fnv1a64:54f583de4de42cee" with GapOppositeModuleEmbeddingFaithfulness.vocabulary
