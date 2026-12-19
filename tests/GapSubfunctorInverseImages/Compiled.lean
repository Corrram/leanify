import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Every subfunctor lies in the preimage of its image.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubfunctorInverseImages/article.tex --lean tests/GapSubfunctorInverseImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubfunctorInverseImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubfunctorInverseImages "article.tex" "fnv1a64:216ead6ce2882100" with GapSubfunctorInverseImages.vocabulary
