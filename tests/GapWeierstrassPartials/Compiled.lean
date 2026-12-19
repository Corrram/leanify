import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Partial derivatives in projective and Jacobian coordinates.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeierstrassPartials/article.tex --lean tests/GapWeierstrassPartials/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeierstrassPartials.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeierstrassPartials "article.tex" "fnv1a64:95b63b7fafe7ac04" with GapWeierstrassPartials.vocabulary
