import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through a universal right lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightKanLiftTriangles/article.tex --lean tests/GapRightKanLiftTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightKanLiftTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightKanLiftTriangles "article.tex" "fnv1a64:943629ca2b2790ca" with GapRightKanLiftTriangles.vocabulary
