import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Invariants in the category of representations.
Regenerate the pin with

    lake exe leanify prepare tests/GapBundledInvariantActions/article.tex --lean tests/GapBundledInvariantActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBundledInvariantActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBundledInvariantActions "article.tex" "fnv1a64:500b442deb0d16cc" with GapBundledInvariantActions.vocabulary
