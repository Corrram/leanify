import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Binary maps on filters.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilterImages/article.tex --lean tests/GapFilterImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilterImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilterImages "article.tex" "fnv1a64:51187c213f7abd0d" with GapFilterImages.vocabulary
