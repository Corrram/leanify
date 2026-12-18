import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factor decompositions and regions of motion.
Regenerate the pin with

    lake exe leanify prepare tests/GapFactorActions/article.tex --lean tests/GapFactorActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFactorActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFactorActions "article.tex" "fnv1a64:d68b66eb1dd3f19c" with GapFactorActions.vocabulary
