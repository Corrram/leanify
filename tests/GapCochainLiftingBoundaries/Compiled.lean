import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The obstruction cocycle of degreewise lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapCochainLiftingBoundaries/article.tex --lean tests/GapCochainLiftingBoundaries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCochainLiftingBoundaries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCochainLiftingBoundaries "article.tex" "fnv1a64:740b54b10fcb3b84" with GapCochainLiftingBoundaries.vocabulary
