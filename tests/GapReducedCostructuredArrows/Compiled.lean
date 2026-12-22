import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reducing a nested costructured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapReducedCostructuredArrows/article.tex --lean tests/GapReducedCostructuredArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReducedCostructuredArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReducedCostructuredArrows "article.tex" "fnv1a64:9bdd679e6ec347da" with GapReducedCostructuredArrows.vocabulary
