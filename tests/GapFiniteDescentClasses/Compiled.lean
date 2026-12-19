import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite-stage descriptions of locally constant maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteDescentClasses/article.tex --lean tests/GapFiniteDescentClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteDescentClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteDescentClasses "article.tex" "fnv1a64:fa81345ca1daad20" with GapFiniteDescentClasses.vocabulary
