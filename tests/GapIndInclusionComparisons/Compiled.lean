import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inclusion of ind-objects into presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndInclusionComparisons/article.tex --lean tests/GapIndInclusionComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndInclusionComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndInclusionComparisons "article.tex" "fnv1a64:d8cfe792245143a8" with GapIndInclusionComparisons.vocabulary
