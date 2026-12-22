import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extremal monomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoOverExtremalImages/article.tex --lean tests/GapMonoOverExtremalImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoOverExtremalImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoOverExtremalImages "article.tex" "fnv1a64:135b36a7dde54578" with GapMonoOverExtremalImages.vocabulary
