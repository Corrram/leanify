import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The leg of a representable ind presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentableIndLegs/article.tex --lean tests/GapRepresentableIndLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentableIndLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentableIndLegs "article.tex" "fnv1a64:4b09965870d39fae" with GapRepresentableIndLegs.vocabulary
