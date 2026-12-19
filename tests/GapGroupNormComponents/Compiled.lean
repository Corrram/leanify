import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The norm on representations.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupNormComponents/article.tex --lean tests/GapGroupNormComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupNormComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupNormComponents "article.tex" "fnv1a64:0f3463a6c52aebc6" with GapGroupNormComponents.vocabulary
