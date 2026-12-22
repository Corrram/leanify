import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying transformation between additive functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveForgetfulTransformations/article.tex --lean tests/GapAdditiveForgetfulTransformations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveForgetfulTransformations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveForgetfulTransformations "article.tex" "fnv1a64:08f23d451824ddeb" with GapAdditiveForgetfulTransformations.vocabulary
