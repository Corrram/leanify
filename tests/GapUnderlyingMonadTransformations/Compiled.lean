import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Natural transformations underlying monad and comonad morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnderlyingMonadTransformations/article.tex --lean tests/GapUnderlyingMonadTransformations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnderlyingMonadTransformations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnderlyingMonadTransformations "article.tex" "fnv1a64:1aba3451cf81ccbc" with GapUnderlyingMonadTransformations.vocabulary
