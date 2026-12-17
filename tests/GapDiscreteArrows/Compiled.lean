import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows and index sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscreteArrows/article.tex --lean tests/GapDiscreteArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscreteArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscreteArrows "article.tex" "fnv1a64:ae1d874e62390a36" with GapDiscreteArrows.vocabulary
