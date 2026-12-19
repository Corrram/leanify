import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a glued section to a mapped member of a presieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresieveImageAmalgamation/article.tex --lean tests/GapPresieveImageAmalgamation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresieveImageAmalgamation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresieveImageAmalgamation "article.tex" "fnv1a64:c0d3b90d4e7cf3cb" with GapPresieveImageAmalgamation.vocabulary
