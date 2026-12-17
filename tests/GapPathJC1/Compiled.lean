import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, the tail, batch JC4): directed paths in a quiver, their concatenation and their weights.
Regenerate the pin with

    lake exe leanify prepare tests/GapPathJC1/article.tex --lean tests/GapPathJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPathJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPathJC1 "article.tex" "fnv1a64:cb3ca69ac02328f9" with GapPathJC1.vocabulary
