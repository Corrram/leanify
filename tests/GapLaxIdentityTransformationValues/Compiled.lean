import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity transformation on a lax functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxIdentityTransformationValues/article.tex --lean tests/GapLaxIdentityTransformationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxIdentityTransformationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxIdentityTransformationValues "article.tex" "fnv1a64:7eb0ce4f67dfffb1" with GapLaxIdentityTransformationValues.vocabulary
