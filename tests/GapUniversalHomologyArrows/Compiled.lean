import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent and lifting through homology.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalHomologyArrows/article.tex --lean tests/GapUniversalHomologyArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalHomologyArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalHomologyArrows "article.tex" "fnv1a64:af37a659bad571ac" with GapUniversalHomologyArrows.vocabulary
