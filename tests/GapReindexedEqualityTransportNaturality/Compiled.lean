import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of equality transport under reindexing.
Regenerate the pin with

    lake exe leanify prepare tests/GapReindexedEqualityTransportNaturality/article.tex --lean tests/GapReindexedEqualityTransportNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReindexedEqualityTransportNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReindexedEqualityTransportNaturality "article.tex" "fnv1a64:d0044cd7bb55a7c1" with GapReindexedEqualityTransportNaturality.vocabulary
