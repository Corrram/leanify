import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The degrees of extended projective resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveDegreeComparison/article.tex --lean tests/GapProjectiveDegreeComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveDegreeComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveDegreeComparison "article.tex" "fnv1a64:ad1f04df17bb33ef" with GapProjectiveDegreeComparison.vocabulary
