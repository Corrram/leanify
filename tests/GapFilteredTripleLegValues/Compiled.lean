import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The legs of the chosen cocone over three objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredTripleLegValues/article.tex --lean tests/GapFilteredTripleLegValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredTripleLegValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredTripleLegValues "article.tex" "fnv1a64:6d52ac5f82619413" with GapFilteredTripleLegValues.vocabulary
