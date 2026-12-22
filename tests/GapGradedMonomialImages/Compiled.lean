import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Decomposing a monomial.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedMonomialImages/article.tex --lean tests/GapGradedMonomialImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedMonomialImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedMonomialImages "article.tex" "fnv1a64:45204d129fa7fd8d" with GapGradedMonomialImages.vocabulary
