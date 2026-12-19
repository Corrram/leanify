import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinate models of complete multipartite graphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquipartiteCoordinates/article.tex --lean tests/GapEquipartiteCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquipartiteCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquipartiteCoordinates "article.tex" "fnv1a64:16a81dc9cf32bf0c" with GapEquipartiteCoordinates.vocabulary
