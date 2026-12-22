import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity comparison for a sheaf on a slice.
Regenerate the pin with

    lake exe leanify prepare tests/GapOverSheafIdentityTransport/article.tex --lean tests/GapOverSheafIdentityTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOverSheafIdentityTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOverSheafIdentityTransport "article.tex" "fnv1a64:99b6c033bee9bf87" with GapOverSheafIdentityTransport.vocabulary
