import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Single rows of several kinds: the line derivative, decomposition monoids, cliques of a size, unique products, the exponents of a polynomial, Birkhoff sums.
Regenerate the pin with

    lake exe leanify prepare tests/GapMixed5/article.tex --lean tests/GapMixed5/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMixed5.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMixed5 "article.tex" "fnv1a64:a17c689b08923eb0" with GapMixed5.vocabulary
