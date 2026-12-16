import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, round 1, batch JC1): signs, equivalence classes, prime factors, Young diagrams, combinatorial lines, binary trees, classes of ZFC sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteJC1/article.tex --lean tests/GapFiniteJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteJC1 "article.tex" "fnv1a64:736ade397e9f1446" with GapFiniteJC1.vocabulary
