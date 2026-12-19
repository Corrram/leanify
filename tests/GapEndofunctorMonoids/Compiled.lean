import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Monads and monoids in endofunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndofunctorMonoids/article.tex --lean tests/GapEndofunctorMonoids/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndofunctorMonoids.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndofunctorMonoids "article.tex" "fnv1a64:7e1134f299c1a43e" with GapEndofunctorMonoids.vocabulary
