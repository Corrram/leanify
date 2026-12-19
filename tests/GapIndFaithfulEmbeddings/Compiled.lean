import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Full embeddings into presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndFaithfulEmbeddings/article.tex --lean tests/GapIndFaithfulEmbeddings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndFaithfulEmbeddings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndFaithfulEmbeddings "article.tex" "fnv1a64:bf3fdb793827ff4c" with GapIndFaithfulEmbeddings.vocabulary
