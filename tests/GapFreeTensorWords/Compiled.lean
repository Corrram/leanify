import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Normal forms and free constructions.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeTensorWords/article.tex --lean tests/GapFreeTensorWords/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeTensorWords.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeTensorWords "article.tex" "fnv1a64:93971a66def72ec6" with GapFreeTensorWords.vocabulary
