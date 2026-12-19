import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting a Yoneda collection in two variables.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaCollectionTransport/article.tex --lean tests/GapYonedaCollectionTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaCollectionTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaCollectionTransport "article.tex" "fnv1a64:b566ca1d08e25238" with GapYonedaCollectionTransport.vocabulary
