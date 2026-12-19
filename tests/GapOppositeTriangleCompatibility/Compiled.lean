import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality of the opposite triangle.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeTriangleCompatibility/article.tex --lean tests/GapOppositeTriangleCompatibility/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeTriangleCompatibility.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeTriangleCompatibility "article.tex" "fnv1a64:7bfdddf2b5a054db" with GapOppositeTriangleCompatibility.vocabulary
