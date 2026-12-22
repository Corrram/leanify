import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting structured arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberStructuredArrows/article.tex --lean tests/GapFiberStructuredArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberStructuredArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberStructuredArrows "article.tex" "fnv1a64:91c5429f62e7cf31" with GapFiberStructuredArrows.vocabulary
