import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The selected nondegenerate simplices lie outside the given subcomplex.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelativeSimplexExclusion/article.tex --lean tests/GapRelativeSimplexExclusion/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelativeSimplexExclusion.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelativeSimplexExclusion "article.tex" "fnv1a64:742933db9b3cd41a" with GapRelativeSimplexExclusion.vocabulary
