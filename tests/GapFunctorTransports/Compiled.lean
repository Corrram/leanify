import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport along equivalences by functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorTransports/article.tex --lean tests/GapFunctorTransports/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorTransports.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorTransports "article.tex" "fnv1a64:0e61572e60a090a8" with GapFunctorTransports.vocabulary
