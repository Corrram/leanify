import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Scalars on left and right homology.
Regenerate the pin with

    lake exe leanify prepare tests/GapScaledHomologyArrows/article.tex --lean tests/GapScaledHomologyArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapScaledHomologyArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapScaledHomologyArrows "article.tex" "fnv1a64:b406fa6badbf8fa6" with GapScaledHomologyArrows.vocabulary
