import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The second leg of a dualized binary cofan.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryCofanSecondLegDuality/article.tex --lean tests/GapBinaryCofanSecondLegDuality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryCofanSecondLegDuality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryCofanSecondLegDuality "article.tex" "fnv1a64:3aaaddde3ad3a33d" with GapBinaryCofanSecondLegDuality.vocabulary
