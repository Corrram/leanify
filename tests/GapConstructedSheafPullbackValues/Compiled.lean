import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The sheafification of a presheaf left Kan extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapConstructedSheafPullbackValues/article.tex --lean tests/GapConstructedSheafPullbackValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConstructedSheafPullbackValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConstructedSheafPullbackValues "article.tex" "fnv1a64:d4cb71d02c983d77" with GapConstructedSheafPullbackValues.vocabulary
