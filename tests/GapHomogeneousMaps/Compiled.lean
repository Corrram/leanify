import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homogeneous maps and adjoint module automorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomogeneousMaps/article.tex --lean tests/GapHomogeneousMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomogeneousMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomogeneousMaps "article.tex" "fnv1a64:c5ced0cc6504526a" with GapHomogeneousMaps.vocabulary
