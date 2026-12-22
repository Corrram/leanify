import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing generator labels and taking free products.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentationRelabellings/article.tex --lean tests/GapPresentationRelabellings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentationRelabellings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentationRelabellings "article.tex" "fnv1a64:fb6d24d2c4a70a7b" with GapPresentationRelabellings.vocabulary
