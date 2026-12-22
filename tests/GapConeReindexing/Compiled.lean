import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universality under change of shape.
Regenerate the pin with

    lake exe leanify prepare tests/GapConeReindexing/article.tex --lean tests/GapConeReindexing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConeReindexing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConeReindexing "article.tex" "fnv1a64:7a4b3c024a5f9e48" with GapConeReindexing.vocabulary
