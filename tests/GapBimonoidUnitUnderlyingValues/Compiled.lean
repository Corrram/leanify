import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying unit of the bimonoid comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapBimonoidUnitUnderlyingValues/article.tex --lean tests/GapBimonoidUnitUnderlyingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBimonoidUnitUnderlyingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBimonoidUnitUnderlyingValues "article.tex" "fnv1a64:4622f7a1f53d71a8" with GapBimonoidUnitUnderlyingValues.vocabulary
