import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coded topological bases.
Regenerate the pin with

    lake exe leanify prepare tests/GapBasisCodeData/article.tex --lean tests/GapBasisCodeData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBasisCodeData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBasisCodeData "article.tex" "fnv1a64:d8d978a356e29a6c" with GapBasisCodeData.vocabulary
