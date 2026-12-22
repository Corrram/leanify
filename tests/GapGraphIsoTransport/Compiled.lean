import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport along graph isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphIsoTransport/article.tex --lean tests/GapGraphIsoTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphIsoTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphIsoTransport "article.tex" "fnv1a64:9e0bd16990a9ede4" with GapGraphIsoTransport.vocabulary
