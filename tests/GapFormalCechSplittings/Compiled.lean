import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Splitting Cech faces.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCechSplittings/article.tex --lean tests/GapFormalCechSplittings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCechSplittings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCechSplittings "article.tex" "fnv1a64:36f14d1463d821ae" with GapFormalCechSplittings.vocabulary
