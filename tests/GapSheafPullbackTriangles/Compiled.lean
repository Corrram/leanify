import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The adjunction triangle for pullback of a sheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafPullbackTriangles/article.tex --lean tests/GapSheafPullbackTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafPullbackTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafPullbackTriangles "article.tex" "fnv1a64:ee226b7152a463c5" with GapSheafPullbackTriangles.vocabulary
