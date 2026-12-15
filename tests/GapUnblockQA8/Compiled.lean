import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch QA): Support, free locus and local rank of a module, free algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockQA8/article.tex --lean tests/GapUnblockQA8/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockQA8.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockQA8 "article.tex" "fnv1a64:f8ce9ef3fb047ac8" with GapUnblockQA8.vocabulary
