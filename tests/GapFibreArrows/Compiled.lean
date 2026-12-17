import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects and arrows in components.
Regenerate the pin with

    lake exe leanify prepare tests/GapFibreArrows/article.tex --lean tests/GapFibreArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFibreArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFibreArrows "article.tex" "fnv1a64:8c88f037014c2e14" with GapFibreArrows.vocabulary
