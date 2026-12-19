import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projection of a cartesian lift in the Grothendieck construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapCartesianLiftProjectionValues/article.tex --lean tests/GapCartesianLiftProjectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCartesianLiftProjectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCartesianLiftProjectionValues "article.tex" "fnv1a64:c5e94498b49812ed" with GapCartesianLiftProjectionValues.vocabulary
