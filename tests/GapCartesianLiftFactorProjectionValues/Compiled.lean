import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projection of the induced morphism into a cartesian lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapCartesianLiftFactorProjectionValues/article.tex --lean tests/GapCartesianLiftFactorProjectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCartesianLiftFactorProjectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCartesianLiftFactorProjectionValues "article.tex" "fnv1a64:ea53bfbe257fd4da" with GapCartesianLiftFactorProjectionValues.vocabulary
