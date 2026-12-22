import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Initial segments and ordinal adjunctions.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrdinalEmbeddingTests/article.tex --lean tests/GapOrdinalEmbeddingTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrdinalEmbeddingTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrdinalEmbeddingTests "article.tex" "fnv1a64:e263907fca2bc046" with GapOrdinalEmbeddingTests.vocabulary
