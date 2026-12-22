import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality and base change of cotangent modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapCotangentTensorMaps/article.tex --lean tests/GapCotangentTensorMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCotangentTensorMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCotangentTensorMaps "article.tex" "fnv1a64:01411d87eafad05b" with GapCotangentTensorMaps.vocabulary
