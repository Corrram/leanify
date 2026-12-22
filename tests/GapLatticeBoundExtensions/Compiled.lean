import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extension by new bounds.
Regenerate the pin with

    lake exe leanify prepare tests/GapLatticeBoundExtensions/article.tex --lean tests/GapLatticeBoundExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLatticeBoundExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLatticeBoundExtensions "article.tex" "fnv1a64:ab0caf86cddf3965" with GapLatticeBoundExtensions.vocabulary
