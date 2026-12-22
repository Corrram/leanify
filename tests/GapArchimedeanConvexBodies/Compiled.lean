import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Convex bodies at the infinite places.
Regenerate the pin with

    lake exe leanify prepare tests/GapArchimedeanConvexBodies/article.tex --lean tests/GapArchimedeanConvexBodies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArchimedeanConvexBodies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArchimedeanConvexBodies "article.tex" "fnv1a64:a4dd87237f4da3f7" with GapArchimedeanConvexBodies.vocabulary
