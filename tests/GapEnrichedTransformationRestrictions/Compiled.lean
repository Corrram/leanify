import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting a graded natural transformation along a map of degrees.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedTransformationRestrictions/article.tex --lean tests/GapEnrichedTransformationRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedTransformationRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedTransformationRestrictions "article.tex" "fnv1a64:2be5f1d1edf218d4" with GapEnrichedTransformationRestrictions.vocabulary
