import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, round 1, batch JC2): largest lower and upper subsets, the graded lexicographic order, top reductions, diagonal lines.
Regenerate the pin with

    lake exe leanify prepare tests/GapLowerJC2/article.tex --lean tests/GapLowerJC2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLowerJC2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLowerJC2 "article.tex" "fnv1a64:b49180c7ae5ead8d" with GapLowerJC2.vocabulary
