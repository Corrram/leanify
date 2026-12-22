import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A weak limit with a chosen cone and a diagram object.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeakUniversalTriangles/article.tex --lean tests/GapWeakUniversalTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeakUniversalTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeakUniversalTriangles "article.tex" "fnv1a64:cb9f1a040e2cc145" with GapWeakUniversalTriangles.vocabulary
