import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component of a transformation between one object diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingleObjectTransformationValues/article.tex --lean tests/GapSingleObjectTransformationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingleObjectTransformationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingleObjectTransformationValues "article.tex" "fnv1a64:c3640afb4cb32fe5" with GapSingleObjectTransformationValues.vocabulary
