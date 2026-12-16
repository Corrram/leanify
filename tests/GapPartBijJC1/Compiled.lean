import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, the tail, batch JC3): partial bijections of two sets, partitions of a set and their parts, maps pieced together.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartBijJC1/article.tex --lean tests/GapPartBijJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartBijJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartBijJC1 "article.tex" "fnv1a64:add04c209a6684cf" with GapPartBijJC1.vocabulary
