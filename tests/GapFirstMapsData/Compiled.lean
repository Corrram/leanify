import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps of first-order structures.
Regenerate the pin with

    lake exe leanify prepare tests/GapFirstMapsData/article.tex --lean tests/GapFirstMapsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFirstMapsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFirstMapsData "article.tex" "fnv1a64:12ae848df6c09632" with GapFirstMapsData.vocabulary
