import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Faithfulness of the forgetful functor on groupoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupoidFunctorImages/article.tex --lean tests/GapGroupoidFunctorImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupoidFunctorImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupoidFunctorImages "article.tex" "fnv1a64:58409792ea223d38" with GapGroupoidFunctorImages.vocabulary
