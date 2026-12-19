import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left identity law for monad algebra maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonadAlgebraIdentityComposites/article.tex --lean tests/GapMonadAlgebraIdentityComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonadAlgebraIdentityComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonadAlgebraIdentityComposites "article.tex" "fnv1a64:9ae4c07ce499647e" with GapMonadAlgebraIdentityComposites.vocabulary
