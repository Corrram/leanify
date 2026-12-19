import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coboundaries of homotopies.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomotopyCoboundaries/article.tex --lean tests/GapHomotopyCoboundaries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomotopyCoboundaries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomotopyCoboundaries "article.tex" "fnv1a64:dbeb67b20beeccb9" with GapHomotopyCoboundaries.vocabulary
