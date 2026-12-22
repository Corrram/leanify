import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting a semidirect product.
Regenerate the pin with

    lake exe leanify prepare tests/GapSemidirectTransport/article.tex --lean tests/GapSemidirectTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSemidirectTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSemidirectTransport "article.tex" "fnv1a64:a7a492818641760f" with GapSemidirectTransport.vocabulary
