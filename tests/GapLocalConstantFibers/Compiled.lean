import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Gluing along clopen fibers.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalConstantFibers/article.tex --lean tests/GapLocalConstantFibers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalConstantFibers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalConstantFibers "article.tex" "fnv1a64:10369c0cbf8e5931" with GapLocalConstantFibers.vocabulary
