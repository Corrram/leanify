import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Affine objects and covering families.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineCoveringFamilies/article.tex --lean tests/GapAffineCoveringFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineCoveringFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineCoveringFamilies "article.tex" "fnv1a64:c34b1847b583f05c" with GapAffineCoveringFamilies.vocabulary
