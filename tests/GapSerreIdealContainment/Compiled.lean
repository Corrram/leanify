import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The ideal of defining relations.
Regenerate the pin with

    lake exe leanify prepare tests/GapSerreIdealContainment/article.tex --lean tests/GapSerreIdealContainment/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSerreIdealContainment.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSerreIdealContainment "article.tex" "fnv1a64:176fd687acf44d67" with GapSerreIdealContainment.vocabulary
