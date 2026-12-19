import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Change of fiber universe preserves the base.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckFiberUniverseComparison/article.tex --lean tests/GapGrothendieckFiberUniverseComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckFiberUniverseComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckFiberUniverseComparison "article.tex" "fnv1a64:30d3544760234d93" with GapGrothendieckFiberUniverseComparison.vocabulary
