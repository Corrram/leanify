import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite bases and images of basis vectors.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteBasisEmbeddings/article.tex --lean tests/GapFiniteBasisEmbeddings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteBasisEmbeddings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteBasisEmbeddings "article.tex" "fnv1a64:9a3e8ab3549b707a" with GapFiniteBasisEmbeddings.vocabulary
