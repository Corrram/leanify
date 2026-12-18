import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pieces of a gluing datum.
Regenerate the pin with

    lake exe leanify prepare tests/GapGluingPiecesData/article.tex --lean tests/GapGluingPiecesData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGluingPiecesData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGluingPiecesData "article.tex" "fnv1a64:ae8f172904a35e9c" with GapGluingPiecesData.vocabulary
