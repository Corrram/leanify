import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Initial functor transport.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialLiftTransport/article.tex --lean tests/GapInitialLiftTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialLiftTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialLiftTransport "article.tex" "fnv1a64:f76b0b2cf36806c8" with GapInitialLiftTransport.vocabulary
