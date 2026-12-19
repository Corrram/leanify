import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component of a bicone morphism at a chosen summand.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiconeArrowProjections/article.tex --lean tests/GapBiconeArrowProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiconeArrowProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiconeArrowProjections "article.tex" "fnv1a64:aeccc1b02083ce01" with GapBiconeArrowProjections.vocabulary
