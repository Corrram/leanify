import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps that preserve divisibility, similar and congruent families, points of a period, the set fixed by an element, multiply transitive actions, strongly concave functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapMixed6/article.tex --lean tests/GapMixed6/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMixed6.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMixed6 "article.tex" "fnv1a64:05c66867a84ae94c" with GapMixed6.vocabulary
