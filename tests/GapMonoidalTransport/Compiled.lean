import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Essential images.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidalTransport/article.tex --lean tests/GapMonoidalTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidalTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidalTransport "article.tex" "fnv1a64:0e40961af70486d7" with GapMonoidalTransport.vocabulary
