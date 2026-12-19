import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the index set of a filter base.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilterEnumerationChanges/article.tex --lean tests/GapFilterEnumerationChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilterEnumerationChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilterEnumerationChanges "article.tex" "fnv1a64:d3174e6e82bd0d86" with GapFilterEnumerationChanges.vocabulary
