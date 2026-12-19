import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Interchange of the binary projections.
Regenerate the pin with

    lake exe leanify prepare tests/GapBraidedFanProjections/article.tex --lean tests/GapBraidedFanProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBraidedFanProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBraidedFanProjections "article.tex" "fnv1a64:ca42d42acf5c7f84" with GapBraidedFanProjections.vocabulary
