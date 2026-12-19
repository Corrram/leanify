import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The presheaf of points of a group object.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalGroupPresheaves/article.tex --lean tests/GapInternalGroupPresheaves/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalGroupPresheaves.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalGroupPresheaves "article.tex" "fnv1a64:6084a0852f76fbd9" with GapInternalGroupPresheaves.vocabulary
