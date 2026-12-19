import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cotangent classes in the quotient by the square.
Regenerate the pin with

    lake exe leanify prepare tests/GapCotangentIdealClasses/article.tex --lean tests/GapCotangentIdealClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCotangentIdealClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCotangentIdealClasses "article.tex" "fnv1a64:28f5af1f074df879" with GapCotangentIdealClasses.vocabulary
