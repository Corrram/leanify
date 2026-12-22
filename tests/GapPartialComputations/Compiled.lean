import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Partial recursive functions of two variables.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartialComputations/article.tex --lean tests/GapPartialComputations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartialComputations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartialComputations "article.tex" "fnv1a64:d377f7c58005e416" with GapPartialComputations.vocabulary
