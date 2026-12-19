import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rotations of product one tuples.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductOneRotations/article.tex --lean tests/GapProductOneRotations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductOneRotations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductOneRotations "article.tex" "fnv1a64:3b779a4a4c19ff8f" with GapProductOneRotations.vocabulary
