import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polynomial representations of projections.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectionValueData/article.tex --lean tests/GapProjectionValueData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectionValueData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectionValueData "article.tex" "fnv1a64:e70c398ed23cde7f" with GapProjectionValueData.vocabulary
