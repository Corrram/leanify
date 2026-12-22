import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the binary product currying comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductCurryingComponents/article.tex --lean tests/GapProductCurryingComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductCurryingComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductCurryingComponents "article.tex" "fnv1a64:cb4072765ec75e64" with GapProductCurryingComponents.vocabulary
