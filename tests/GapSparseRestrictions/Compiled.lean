import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of sparse families.
Regenerate the pin with

    lake exe leanify prepare tests/GapSparseRestrictions/article.tex --lean tests/GapSparseRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSparseRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSparseRestrictions "article.tex" "fnv1a64:9451a398b2b57e2a" with GapSparseRestrictions.vocabulary
