import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reindexing a bicone commutes with functorial transport.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiconeIndexTransport/article.tex --lean tests/GapBiconeIndexTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiconeIndexTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiconeIndexTransport "article.tex" "fnv1a64:b77ae0b661958cf2" with GapBiconeIndexTransport.vocabulary
