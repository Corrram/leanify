import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, round 1, batch JC1): monomial orders, closure operators, upper and lower sets, order ideals, increasing sequences.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderJC1/article.tex --lean tests/GapOrderJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderJC1 "article.tex" "fnv1a64:4229de548eec94bf" with GapOrderJC1.vocabulary
