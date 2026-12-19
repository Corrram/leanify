import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing maps at a later stage.
Regenerate the pin with

    lake exe leanify prepare tests/GapEventualSchemeComparisons/article.tex --lean tests/GapEventualSchemeComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEventualSchemeComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEventualSchemeComparisons "article.tex" "fnv1a64:9f3ffc7799a4a061" with GapEventualSchemeComparisons.vocabulary
