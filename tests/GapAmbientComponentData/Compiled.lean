import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components before deletion.
Regenerate the pin with

    lake exe leanify prepare tests/GapAmbientComponentData/article.tex --lean tests/GapAmbientComponentData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAmbientComponentData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAmbientComponentData "article.tex" "fnv1a64:755e7ee7b5a2857d" with GapAmbientComponentData.vocabulary
