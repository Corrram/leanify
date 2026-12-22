import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal unit of the total right derived functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightDerivedUnitUniversality/article.tex --lean tests/GapRightDerivedUnitUniversality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightDerivedUnitUniversality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightDerivedUnitUniversality "article.tex" "fnv1a64:3b0540f49e1d982d" with GapRightDerivedUnitUniversality.vocabulary
