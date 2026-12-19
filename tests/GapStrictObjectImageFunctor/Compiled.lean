import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality on the strict image of a member of an indexed family.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictObjectImageFunctor/article.tex --lean tests/GapStrictObjectImageFunctor/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictObjectImageFunctor.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictObjectImageFunctor "article.tex" "fnv1a64:4005720bef5b2e2b" with GapStrictObjectImageFunctor.vocabulary
