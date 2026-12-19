import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cancellation of a coevaluation against an evaluation in an exact pairing.
Regenerate the pin with

    lake exe leanify prepare tests/GapExactPairingTriangle/article.tex --lean tests/GapExactPairingTriangle/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExactPairingTriangle.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExactPairingTriangle "article.tex" "fnv1a64:85ef7bbf6177af7f" with GapExactPairingTriangle.vocabulary
