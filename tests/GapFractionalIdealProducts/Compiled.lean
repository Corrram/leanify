import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products of ideals and their images.
Regenerate the pin with

    lake exe leanify prepare tests/GapFractionalIdealProducts/article.tex --lean tests/GapFractionalIdealProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFractionalIdealProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFractionalIdealProducts "article.tex" "fnv1a64:6e937461cda52bf3" with GapFractionalIdealProducts.vocabulary
