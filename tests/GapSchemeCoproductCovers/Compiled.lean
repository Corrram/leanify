import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Single object covers by coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeCoproductCovers/article.tex --lean tests/GapSchemeCoproductCovers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeCoproductCovers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeCoproductCovers "article.tex" "fnv1a64:7b7e8ecc39d0e5c5" with GapSchemeCoproductCovers.vocabulary
