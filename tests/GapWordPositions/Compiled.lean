import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Insertion and substitution in words.
Regenerate the pin with

    lake exe leanify prepare tests/GapWordPositions/article.tex --lean tests/GapWordPositions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWordPositions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWordPositions "article.tex" "fnv1a64:5cfc0cc347659d31" with GapWordPositions.vocabulary
