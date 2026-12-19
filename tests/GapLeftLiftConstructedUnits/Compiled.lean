import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit of a left lift from a given cell.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftLiftConstructedUnits/article.tex --lean tests/GapLeftLiftConstructedUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftLiftConstructedUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftLiftConstructedUnits "article.tex" "fnv1a64:f8e510a306487af8" with GapLeftLiftConstructedUnits.vocabulary
