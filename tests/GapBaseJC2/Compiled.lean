import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, round 1, batch JC2): matroids given by their bases or independent sets, direct sums, bonds and bridges, cyclically reduced words, cyclic words, binary trees.
Regenerate the pin with

    lake exe leanify prepare tests/GapBaseJC2/article.tex --lean tests/GapBaseJC2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBaseJC2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBaseJC2 "article.tex" "fnv1a64:e2752969e80fd50e" with GapBaseJC2.vocabulary
