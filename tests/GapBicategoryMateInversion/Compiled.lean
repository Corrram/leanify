import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverting the mate correspondence.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryMateInversion/article.tex --lean tests/GapBicategoryMateInversion/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryMateInversion.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryMateInversion "article.tex" "fnv1a64:71bda363730364c9" with GapBicategoryMateInversion.vocabulary
