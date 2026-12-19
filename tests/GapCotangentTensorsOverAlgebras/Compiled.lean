import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The cotangent differential after base change.
Regenerate the pin with

    lake exe leanify prepare tests/GapCotangentTensorsOverAlgebras/article.tex --lean tests/GapCotangentTensorsOverAlgebras/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCotangentTensorsOverAlgebras.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCotangentTensorsOverAlgebras "article.tex" "fnv1a64:f9684c4a4a3377cb" with GapCotangentTensorsOverAlgebras.vocabulary
