import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The base field of a CM extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapRealSubfieldTransfers/article.tex --lean tests/GapRealSubfieldTransfers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRealSubfieldTransfers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRealSubfieldTransfers "article.tex" "fnv1a64:3db0f0f3c1390373" with GapRealSubfieldTransfers.vocabulary
