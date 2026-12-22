import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps into sublattices.
Regenerate the pin with

    lake exe leanify prepare tests/GapLatticeInclusionActions/article.tex --lean tests/GapLatticeInclusionActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLatticeInclusionActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLatticeInclusionActions "article.tex" "fnv1a64:3bf22deafc0a9400" with GapLatticeInclusionActions.vocabulary
