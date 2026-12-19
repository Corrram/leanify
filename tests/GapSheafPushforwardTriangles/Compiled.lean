import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The adjunction triangle for a continuous and cocontinuous functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafPushforwardTriangles/article.tex --lean tests/GapSheafPushforwardTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafPushforwardTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafPushforwardTriangles "article.tex" "fnv1a64:e4cba06362bab4ef" with GapSheafPushforwardTriangles.vocabulary
