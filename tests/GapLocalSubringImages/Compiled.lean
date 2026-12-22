import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images of local subrings.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalSubringImages/article.tex --lean tests/GapLocalSubringImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalSubringImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalSubringImages "article.tex" "fnv1a64:07df5c455397c6e9" with GapLocalSubringImages.vocabulary
