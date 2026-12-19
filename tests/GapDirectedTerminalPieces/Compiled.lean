import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Small subsets with a terminal object.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectedTerminalPieces/article.tex --lean tests/GapDirectedTerminalPieces/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectedTerminalPieces.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectedTerminalPieces "article.tex" "fnv1a64:eb1c0b632daf1ffc" with GapDirectedTerminalPieces.vocabulary
