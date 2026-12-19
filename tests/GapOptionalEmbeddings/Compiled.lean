import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Embeddings and optional values.
Regenerate the pin with

    lake exe leanify prepare tests/GapOptionalEmbeddings/article.tex --lean tests/GapOptionalEmbeddings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOptionalEmbeddings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOptionalEmbeddings "article.tex" "fnv1a64:5b0b2ff800109ce9" with GapOptionalEmbeddings.vocabulary
