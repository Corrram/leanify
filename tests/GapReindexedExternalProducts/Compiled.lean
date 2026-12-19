import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reindexing the external product.
Regenerate the pin with

    lake exe leanify prepare tests/GapReindexedExternalProducts/article.tex --lean tests/GapReindexedExternalProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReindexedExternalProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReindexedExternalProducts "article.tex" "fnv1a64:eaa266adf8329fba" with GapReindexedExternalProducts.vocabulary
