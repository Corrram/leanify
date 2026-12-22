import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The same arrow in a slice and a coslice.
Regenerate the pin with

    lake exe leanify prepare tests/GapSliceArrowProperties/article.tex --lean tests/GapSliceArrowProperties/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSliceArrowProperties.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSliceArrowProperties "article.tex" "fnv1a64:5cfcf0136b10bdbc" with GapSliceArrowProperties.vocabulary
