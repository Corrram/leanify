import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of germs along filters.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilterGermOperations/article.tex --lean tests/GapFilterGermOperations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilterGermOperations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilterGermOperations "article.tex" "fnv1a64:079a670e9e8eb07a" with GapFilterGermOperations.vocabulary
