import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The coimage projection via the categorical image.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianCoimageProjectionComparisons/article.tex --lean tests/GapAbelianCoimageProjectionComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianCoimageProjectionComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianCoimageProjectionComparisons "article.tex" "fnv1a64:67accb3ef0c90cc3" with GapAbelianCoimageProjectionComparisons.vocabulary
