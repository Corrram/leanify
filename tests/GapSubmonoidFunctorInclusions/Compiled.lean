import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a submonoid functor inclusion.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubmonoidFunctorInclusions/article.tex --lean tests/GapSubmonoidFunctorInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubmonoidFunctorInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubmonoidFunctorInclusions "article.tex" "fnv1a64:de613938f5f3c26c" with GapSubmonoidFunctorInclusions.vocabulary
