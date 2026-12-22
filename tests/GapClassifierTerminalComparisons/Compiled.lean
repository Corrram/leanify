import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Subobject classifiers.
Regenerate the pin with

    lake exe leanify prepare tests/GapClassifierTerminalComparisons/article.tex --lean tests/GapClassifierTerminalComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClassifierTerminalComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClassifierTerminalComparisons "article.tex" "fnv1a64:72be947733e2b600" with GapClassifierTerminalComparisons.vocabulary
