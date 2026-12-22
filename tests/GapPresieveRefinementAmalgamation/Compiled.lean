import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a glued section along a singleton refinement.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresieveRefinementAmalgamation/article.tex --lean tests/GapPresieveRefinementAmalgamation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresieveRefinementAmalgamation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresieveRefinementAmalgamation "article.tex" "fnv1a64:3ca82d7bee333275" with GapPresieveRefinementAmalgamation.vocabulary
