import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, round 1, batch JC1): morphisms and coverings of quivers.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuiverJC1/article.tex --lean tests/GapQuiverJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuiverJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuiverJC1 "article.tex" "fnv1a64:e2c97942c284ed55" with GapQuiverJC1.vocabulary
