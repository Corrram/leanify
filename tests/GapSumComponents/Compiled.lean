import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Direct sums of indexed systems of submodules.
Regenerate the pin with

    lake exe leanify prepare tests/GapSumComponents/article.tex --lean tests/GapSumComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSumComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSumComponents "article.tex" "fnv1a64:66bc5f8df4448794" with GapSumComponents.vocabulary
