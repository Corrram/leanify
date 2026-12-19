import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Congruences on quotient monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulCongruenceChains/article.tex --lean tests/GapMulCongruenceChains/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulCongruenceChains.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulCongruenceChains "article.tex" "fnv1a64:45fcfda6e56c2369" with GapMulCongruenceChains.vocabulary
