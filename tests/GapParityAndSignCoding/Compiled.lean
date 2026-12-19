import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Parity and sign coding.
Regenerate the pin with

    lake exe leanify prepare tests/GapParityAndSignCoding/article.tex --lean tests/GapParityAndSignCoding/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapParityAndSignCoding.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapParityAndSignCoding "article.tex" "fnv1a64:2990583ce003e4b8" with GapParityAndSignCoding.vocabulary
