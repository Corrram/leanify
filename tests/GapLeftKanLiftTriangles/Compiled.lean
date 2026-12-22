import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through a universal left lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftKanLiftTriangles/article.tex --lean tests/GapLeftKanLiftTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftKanLiftTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftKanLiftTriangles "article.tex" "fnv1a64:33662e8734fac87f" with GapLeftKanLiftTriangles.vocabulary
