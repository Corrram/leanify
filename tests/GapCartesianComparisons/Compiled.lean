import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison with chosen pullbacks and pushouts.
Regenerate the pin with

    lake exe leanify prepare tests/GapCartesianComparisons/article.tex --lean tests/GapCartesianComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCartesianComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCartesianComparisons "article.tex" "fnv1a64:c9814c426fe2c925" with GapCartesianComparisons.vocabulary
