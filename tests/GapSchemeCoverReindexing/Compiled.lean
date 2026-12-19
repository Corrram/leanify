import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing indices of scheme covers.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeCoverReindexing/article.tex --lean tests/GapSchemeCoverReindexing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeCoverReindexing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeCoverReindexing "article.tex" "fnv1a64:d6d0b3fd9e55c7c0" with GapSchemeCoverReindexing.vocabulary
