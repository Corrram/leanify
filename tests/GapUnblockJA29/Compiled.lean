import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 2): Associates, invariant subsets and star subalgebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA29/article.tex --lean tests/GapUnblockJA29/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA29.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA29 "article.tex" "fnv1a64:6ab78d9cc61c85a4" with GapUnblockJA29.vocabulary
