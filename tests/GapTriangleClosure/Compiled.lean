import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Closure under distinguished triangles.
Regenerate the pin with

    lake exe leanify prepare tests/GapTriangleClosure/article.tex --lean tests/GapTriangleClosure/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTriangleClosure.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTriangleClosure "article.tex" "fnv1a64:149442d65a7daeed" with GapTriangleClosure.vocabulary
