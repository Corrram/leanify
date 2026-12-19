import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first projection law for an internal symmetric relation.
Regenerate the pin with

    lake exe leanify prepare tests/GapSymmetricInternalTypeValues/article.tex --lean tests/GapSymmetricInternalTypeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSymmetricInternalTypeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSymmetricInternalTypeValues "article.tex" "fnv1a64:4d29672019da42e4" with GapSymmetricInternalTypeValues.vocabulary
