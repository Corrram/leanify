import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting module structures under sheafification.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveSheafificationMaps/article.tex --lean tests/GapAdditiveSheafificationMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveSheafificationMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveSheafificationMaps "article.tex" "fnv1a64:3d03c94b9ad4e2cf" with GapAdditiveSheafificationMaps.vocabulary
