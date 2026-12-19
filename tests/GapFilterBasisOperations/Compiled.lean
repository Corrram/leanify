import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images and intersections of filter bases.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilterBasisOperations/article.tex --lean tests/GapFilterBasisOperations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilterBasisOperations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilterBasisOperations "article.tex" "fnv1a64:14c14dbff80ce0a9" with GapFilterBasisOperations.vocabulary
