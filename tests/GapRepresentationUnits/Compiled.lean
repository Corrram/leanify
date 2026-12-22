import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Invertible operators from a group action.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentationUnits/article.tex --lean tests/GapRepresentationUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentationUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentationUnits "article.tex" "fnv1a64:40c540546f8de57a" with GapRepresentationUnits.vocabulary
