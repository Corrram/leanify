import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Parameters of a Weierstrass change of variables.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeierstrassParametersData/article.tex --lean tests/GapWeierstrassParametersData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeierstrassParametersData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeierstrassParametersData "article.tex" "fnv1a64:7c2ab18f553ddbf6" with GapWeierstrassParametersData.vocabulary
