import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reindexing monomials.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonomialIndexTransport/article.tex --lean tests/GapMonomialIndexTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonomialIndexTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonomialIndexTransport "article.tex" "fnv1a64:2ffa290188d61f6f" with GapMonomialIndexTransport.vocabulary
