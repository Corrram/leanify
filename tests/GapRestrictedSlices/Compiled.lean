import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition in restricted slices and coslices.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedSlices/article.tex --lean tests/GapRestrictedSlices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedSlices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedSlices "article.tex" "fnv1a64:a53a2d6fdf748ac2" with GapRestrictedSlices.vocabulary
