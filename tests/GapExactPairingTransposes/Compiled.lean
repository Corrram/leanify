import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transposing along an exact pairing.
Regenerate the pin with

    lake exe leanify prepare tests/GapExactPairingTransposes/article.tex --lean tests/GapExactPairingTransposes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExactPairingTransposes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExactPairingTransposes "article.tex" "fnv1a64:4c3f962ae3f38ee5" with GapExactPairingTransposes.vocabulary
