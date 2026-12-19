import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Local presentations without relations.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafBasisPresentations/article.tex --lean tests/GapSheafBasisPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafBasisPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafBasisPresentations "article.tex" "fnv1a64:51af0051ddf9e467" with GapSheafBasisPresentations.vocabulary
