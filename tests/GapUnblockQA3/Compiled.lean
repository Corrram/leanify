import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch QA): Euclidean projections and reflections, rational functions over two fields.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockQA3/article.tex --lean tests/GapUnblockQA3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockQA3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockQA3 "article.tex" "fnv1a64:70770096d05322ba" with GapUnblockQA3.vocabulary
