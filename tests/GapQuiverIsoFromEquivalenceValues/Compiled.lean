import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the isomorphism induced by a quiver equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuiverIsoFromEquivalenceValues/article.tex --lean tests/GapQuiverIsoFromEquivalenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuiverIsoFromEquivalenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuiverIsoFromEquivalenceValues "article.tex" "fnv1a64:b1bc85627f1d435c" with GapQuiverIsoFromEquivalenceValues.vocabulary
