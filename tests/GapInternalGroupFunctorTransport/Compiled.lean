import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Isomorphisms of internal groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalGroupFunctorTransport/article.tex --lean tests/GapInternalGroupFunctorTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalGroupFunctorTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalGroupFunctorTransport "article.tex" "fnv1a64:80900a86e81fae10" with GapInternalGroupFunctorTransport.vocabulary
