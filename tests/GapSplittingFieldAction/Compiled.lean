import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The Galois action on roots.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplittingFieldAction/article.tex --lean tests/GapSplittingFieldAction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplittingFieldAction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplittingFieldAction "article.tex" "fnv1a64:9b1211e4a38ffaee" with GapSplittingFieldAction.vocabulary
