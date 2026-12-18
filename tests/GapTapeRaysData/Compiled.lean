import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rays of a Turing tape.
Regenerate the pin with

    lake exe leanify prepare tests/GapTapeRaysData/article.tex --lean tests/GapTapeRaysData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTapeRaysData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTapeRaysData "article.tex" "fnv1a64:69cdaeb14967bb6c" with GapTapeRaysData.vocabulary
