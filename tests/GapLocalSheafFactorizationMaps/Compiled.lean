import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Local surjectivity of the first factor of a sheaf map.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalSheafFactorizationMaps/article.tex --lean tests/GapLocalSheafFactorizationMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalSheafFactorizationMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalSheafFactorizationMaps "article.tex" "fnv1a64:d8a82147c54ad25b" with GapLocalSheafFactorizationMaps.vocabulary
