import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The internal hom adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalHomAdjunctions/article.tex --lean tests/GapInternalHomAdjunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalHomAdjunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalHomAdjunctions "article.tex" "fnv1a64:bf1d9ac087d57a3a" with GapInternalHomAdjunctions.vocabulary
