import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reindexing products and coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapReindexedProducts/article.tex --lean tests/GapReindexedProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReindexedProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReindexedProducts "article.tex" "fnv1a64:aa5d751cee4f276e" with GapReindexedProducts.vocabulary
