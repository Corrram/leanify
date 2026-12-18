import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two composites of a valuative square.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuativeCompositesData/article.tex --lean tests/GapValuativeCompositesData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuativeCompositesData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuativeCompositesData "article.tex" "fnv1a64:f97b356bfd327cec" with GapValuativeCompositesData.vocabulary
