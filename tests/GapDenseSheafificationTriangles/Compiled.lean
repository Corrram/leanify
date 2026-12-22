import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sheafification on a dense subsite.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseSheafificationTriangles/article.tex --lean tests/GapDenseSheafificationTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseSheafificationTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseSheafificationTriangles "article.tex" "fnv1a64:9777bd898409b974" with GapDenseSheafificationTriangles.vocabulary
