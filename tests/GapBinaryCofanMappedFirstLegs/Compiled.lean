import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first leg of a mapped binary cofan.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryCofanMappedFirstLegs/article.tex --lean tests/GapBinaryCofanMappedFirstLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryCofanMappedFirstLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryCofanMappedFirstLegs "article.tex" "fnv1a64:7271fdf41437e071" with GapBinaryCofanMappedFirstLegs.vocabulary
