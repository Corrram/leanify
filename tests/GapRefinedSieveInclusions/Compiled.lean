import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Refinement by a family of covers.
Regenerate the pin with

    lake exe leanify prepare tests/GapRefinedSieveInclusions/article.tex --lean tests/GapRefinedSieveInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRefinedSieveInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRefinedSieveInclusions "article.tex" "fnv1a64:33194b755687f3fa" with GapRefinedSieveInclusions.vocabulary
