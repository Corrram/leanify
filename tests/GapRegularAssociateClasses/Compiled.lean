import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Associate classes of nonzero divisors.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularAssociateClasses/article.tex --lean tests/GapRegularAssociateClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularAssociateClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularAssociateClasses "article.tex" "fnv1a64:3a05dedbccd42fc0" with GapRegularAssociateClasses.vocabulary
