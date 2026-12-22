import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Choosing a chart through a point.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointedAtlasData/article.tex --lean tests/GapPointedAtlasData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointedAtlasData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointedAtlasData "article.tex" "fnv1a64:c18503de3e013eca" with GapPointedAtlasData.vocabulary
