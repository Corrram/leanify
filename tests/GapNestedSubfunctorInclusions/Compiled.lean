import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inclusions between subfunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapNestedSubfunctorInclusions/article.tex --lean tests/GapNestedSubfunctorInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNestedSubfunctorInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNestedSubfunctorInclusions "article.tex" "fnv1a64:c5b3b98bdab35252" with GapNestedSubfunctorInclusions.vocabulary
