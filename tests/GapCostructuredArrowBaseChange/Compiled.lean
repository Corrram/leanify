import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Costructured arrow comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredArrowBaseChange/article.tex --lean tests/GapCostructuredArrowBaseChange/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredArrowBaseChange.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredArrowBaseChange "article.tex" "fnv1a64:5173e1b9877a11a7" with GapCostructuredArrowBaseChange.vocabulary
