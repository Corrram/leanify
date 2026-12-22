import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products over admissible absolute values.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdmissibleProducts/article.tex --lean tests/GapAdmissibleProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdmissibleProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdmissibleProducts "article.tex" "fnv1a64:7825cc5def220c2e" with GapAdmissibleProducts.vocabulary
