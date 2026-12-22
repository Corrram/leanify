import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying section after a map of presheaves over a base.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafOverElementImages/article.tex --lean tests/GapPresheafOverElementImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafOverElementImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafOverElementImages "article.tex" "fnv1a64:f2feef034fc1e4f4" with GapPresheafOverElementImages.vocabulary
