import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a matching family after refinement.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatchingFamilyRefinementComponents/article.tex --lean tests/GapMatchingFamilyRefinementComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatchingFamilyRefinementComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatchingFamilyRefinementComponents "article.tex" "fnv1a64:0d3132d313da9903" with GapMatchingFamilyRefinementComponents.vocabulary
