import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, the tail, batch JC4): compositions of a natural number, integer partitions.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompJC1/article.tex --lean tests/GapCompJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompJC1 "article.tex" "fnv1a64:d2135a295b25f7bf" with GapCompJC1.vocabulary
