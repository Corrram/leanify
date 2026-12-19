import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The degrees of extended injective resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectiveDegreeComparison/article.tex --lean tests/GapInjectiveDegreeComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectiveDegreeComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectiveDegreeComparison "article.tex" "fnv1a64:a0315f042f87ad9b" with GapInjectiveDegreeComparison.vocabulary
