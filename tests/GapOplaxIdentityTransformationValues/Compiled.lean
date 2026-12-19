import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity transformation on an oplax functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxIdentityTransformationValues/article.tex --lean tests/GapOplaxIdentityTransformationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxIdentityTransformationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxIdentityTransformationValues "article.tex" "fnv1a64:e6bd6e59b3b05dac" with GapOplaxIdentityTransformationValues.vocabulary
