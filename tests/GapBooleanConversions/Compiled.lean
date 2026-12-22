import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Between Boolean rings and Boolean algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapBooleanConversions/article.tex --lean tests/GapBooleanConversions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBooleanConversions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBooleanConversions "article.tex" "fnv1a64:77a63c3c4b5f3f90" with GapBooleanConversions.vocabulary
