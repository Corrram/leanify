import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivariance over a composite scalar map.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionMapScalarIdentity/article.tex --lean tests/GapActionMapScalarIdentity/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionMapScalarIdentity.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionMapScalarIdentity "article.tex" "fnv1a64:b7f642a578fac8ff" with GapActionMapScalarIdentity.vocabulary
