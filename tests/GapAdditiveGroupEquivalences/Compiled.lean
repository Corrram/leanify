import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing notation for groups and rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveGroupEquivalences/article.tex --lean tests/GapAdditiveGroupEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveGroupEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveGroupEquivalences "article.tex" "fnv1a64:61f33e331b6f72f6" with GapAdditiveGroupEquivalences.vocabulary
