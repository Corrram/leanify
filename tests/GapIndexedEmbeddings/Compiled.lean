import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Embedding and encoding dependent pairs.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexedEmbeddings/article.tex --lean tests/GapIndexedEmbeddings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexedEmbeddings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexedEmbeddings "article.tex" "fnv1a64:284e2518050b49d4" with GapIndexedEmbeddings.vocabulary
