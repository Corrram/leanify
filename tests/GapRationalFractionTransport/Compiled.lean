import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting rational functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRationalFractionTransport/article.tex --lean tests/GapRationalFractionTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRationalFractionTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRationalFractionTransport "article.tex" "fnv1a64:16c93b81a30ed03c" with GapRationalFractionTransport.vocabulary
