import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of the descent map from a colimit of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetCoconeDescentValues/article.tex --lean tests/GapSetCoconeDescentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetCoconeDescentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetCoconeDescentValues "article.tex" "fnv1a64:0c68e1e0dbd31154" with GapSetCoconeDescentValues.vocabulary
