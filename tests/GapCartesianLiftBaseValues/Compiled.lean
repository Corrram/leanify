import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The base of a Cartesian lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapCartesianLiftBaseValues/article.tex --lean tests/GapCartesianLiftBaseValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCartesianLiftBaseValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCartesianLiftBaseValues "article.tex" "fnv1a64:c8f59c9a8ade54a1" with GapCartesianLiftBaseValues.vocabulary
