import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recoloring combinatorial subspaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonochromaticRestrictions/article.tex --lean tests/GapMonochromaticRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonochromaticRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonochromaticRestrictions "article.tex" "fnv1a64:678d237dccfb8b68" with GapMonochromaticRestrictions.vocabulary
