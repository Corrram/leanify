import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Embedding sets of field extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapFieldEmbeddingCorrespondences/article.tex --lean tests/GapFieldEmbeddingCorrespondences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFieldEmbeddingCorrespondences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFieldEmbeddingCorrespondences "article.tex" "fnv1a64:a268143493a3672e" with GapFieldEmbeddingCorrespondences.vocabulary
