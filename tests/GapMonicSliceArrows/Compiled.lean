import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Triangles of monomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonicSliceArrows/article.tex --lean tests/GapMonicSliceArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonicSliceArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonicSliceArrows "article.tex" "fnv1a64:797c6798bfaa0d7f" with GapMonicSliceArrows.vocabulary
