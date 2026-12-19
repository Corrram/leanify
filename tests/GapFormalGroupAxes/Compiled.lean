import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restrictions of formal groups to the coordinate axes.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalGroupAxes/article.tex --lean tests/GapFormalGroupAxes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalGroupAxes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalGroupAxes "article.tex" "fnv1a64:cc3d3bda92824d33" with GapFormalGroupAxes.vocabulary
