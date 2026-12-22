import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Additivity in the Jacobi–Zariski sequence.
Regenerate the pin with

    lake exe leanify prepare tests/GapCotangentBoundarySums/article.tex --lean tests/GapCotangentBoundarySums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCotangentBoundarySums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCotangentBoundarySums "article.tex" "fnv1a64:c7cc900128e3356f" with GapCotangentBoundarySums.vocabulary
