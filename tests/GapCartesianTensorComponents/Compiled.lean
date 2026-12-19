import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a cartesian tensor arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapCartesianTensorComponents/article.tex --lean tests/GapCartesianTensorComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCartesianTensorComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCartesianTensorComponents "article.tex" "fnv1a64:f4bdbaf5237e278e" with GapCartesianTensorComponents.vocabulary
