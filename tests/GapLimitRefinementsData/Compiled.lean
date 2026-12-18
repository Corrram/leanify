import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Refinements over a scheme limit.
Regenerate the pin with

    lake exe leanify prepare tests/GapLimitRefinementsData/article.tex --lean tests/GapLimitRefinementsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLimitRefinementsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLimitRefinementsData "article.tex" "fnv1a64:75d5e049056cba09" with GapLimitRefinementsData.vocabulary
