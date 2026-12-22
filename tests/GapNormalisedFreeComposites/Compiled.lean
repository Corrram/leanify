import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Normalisation of a composite in the free bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapNormalisedFreeComposites/article.tex --lean tests/GapNormalisedFreeComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNormalisedFreeComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNormalisedFreeComposites "article.tex" "fnv1a64:968e1b6e4f157d81" with GapNormalisedFreeComposites.vocabulary
