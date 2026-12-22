import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Weierstrass division in complete rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeierstrassDivision/article.tex --lean tests/GapWeierstrassDivision/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeierstrassDivision.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeierstrassDivision "article.tex" "fnv1a64:08e9c1bcea2074a9" with GapWeierstrassDivision.vocabulary
