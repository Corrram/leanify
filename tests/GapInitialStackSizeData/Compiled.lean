import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lengths of stacks at initialization.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialStackSizeData/article.tex --lean tests/GapInitialStackSizeData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialStackSizeData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialStackSizeData "article.tex" "fnv1a64:d1dbe6544fee0e84" with GapInitialStackSizeData.vocabulary
