import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of a graded isomorphism along a degree map.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedReindexIsoValues/article.tex --lean tests/GapGradedReindexIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedReindexIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedReindexIsoValues "article.tex" "fnv1a64:ebfbd27dedb1d063" with GapGradedReindexIsoValues.vocabulary
