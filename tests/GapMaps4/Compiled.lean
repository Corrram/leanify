import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger that the families, the third type and the verbs opened: indicators, maps from a normed field, linearly independent families, continuous translations and star.
Regenerate the pin with

    lake exe leanify prepare tests/GapMaps4/article.tex --lean tests/GapMaps4/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMaps4.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMaps4 "article.tex" "fnv1a64:7f619886dbe7509d" with GapMaps4.vocabulary
