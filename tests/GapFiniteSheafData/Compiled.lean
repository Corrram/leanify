import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sheaves with finite local presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteSheafData/article.tex --lean tests/GapFiniteSheafData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteSheafData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteSheafData "article.tex" "fnv1a64:c001d06271833321" with GapFiniteSheafData.vocabulary
