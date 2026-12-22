import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Filtered presentations of presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredPresheaves/article.tex --lean tests/GapFilteredPresheaves/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredPresheaves.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredPresheaves "article.tex" "fnv1a64:044eda0039240a22" with GapFilteredPresheaves.vocabulary
