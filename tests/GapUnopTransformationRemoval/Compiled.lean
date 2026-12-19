import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a transformation between doubly opposite functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnopTransformationRemoval/article.tex --lean tests/GapUnopTransformationRemoval/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnopTransformationRemoval.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnopTransformationRemoval "article.tex" "fnv1a64:c285601d80cf0ed8" with GapUnopTransformationRemoval.vocabulary
