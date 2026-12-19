import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homogeneous parts of submodules and ideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomogeneousMembership/article.tex --lean tests/GapHomogeneousMembership/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomogeneousMembership.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomogeneousMembership "article.tex" "fnv1a64:c6010daf3aab2d09" with GapHomogeneousMembership.vocabulary
