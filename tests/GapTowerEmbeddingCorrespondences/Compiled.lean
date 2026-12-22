import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Embeddings in towers.
Regenerate the pin with

    lake exe leanify prepare tests/GapTowerEmbeddingCorrespondences/article.tex --lean tests/GapTowerEmbeddingCorrespondences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTowerEmbeddingCorrespondences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTowerEmbeddingCorrespondences "article.tex" "fnv1a64:79052e5fa31ce1fd" with GapTowerEmbeddingCorrespondences.vocabulary
