import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extension from a dense subsite.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseRestrictionExtension/article.tex --lean tests/GapDenseRestrictionExtension/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseRestrictionExtension.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseRestrictionExtension "article.tex" "fnv1a64:a89707a6d051e19a" with GapDenseRestrictionExtension.vocabulary
