import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of restricted slice objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedSliceConstructors/article.tex --lean tests/GapRestrictedSliceConstructors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedSliceConstructors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedSliceConstructors "article.tex" "fnv1a64:1855760ab02d6bc6" with GapRestrictedSliceConstructors.vocabulary
